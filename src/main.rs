use pandsysroots::{C, Options, Poly, System};
use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::time::Instant;

fn poly_n<const K: usize>(terms: &[([u32; K], f64)]) -> Poly {
    let mut map: BTreeMap<[u32; K], f64> = BTreeMap::new();
    for &(e, v) in terms {
        if v.abs() > 0.0 {
            *map.entry(e).or_insert(0.0) += v;
        }
    }
    let vec: Vec<(Vec<u32>, C)> = map
        .into_iter()
        .filter(|(_, v)| v.abs() > 1e-15)
        .map(|(e, v)| (e.to_vec(), C::new(v, 0.0)))
        .collect();
    Poly::new(K, &vec)
}

/// Independent check of all 21 Cartesian Newtonian force-balance equations for 7 bodies.
fn newtonian_21_err(q: &[[f64; 3]; 7], m: &[f64; 7]) -> (f64, f64) {
    let mtot: f64 = m.iter().sum();
    let mut cm = [0.0; 3];
    for i in 0..7 {
        for d in 0..3 {
            cm[d] += m[i] * q[i][d] / mtot;
        }
    }
    let mut f = [[0.0; 3]; 7];
    for i in 0..7 {
        for j in 0..7 {
            if i == j {
                continue;
            }
            let dx = q[i][0] - q[j][0];
            let dy = q[i][1] - q[j][1];
            let dz = q[i][2] - q[j][2];
            let r2 = dx * dx + dy * dy + dz * dz;
            let inv3 = 1.0 / (r2 * r2.sqrt());
            f[i][0] += m[j] * dx * inv3;
            f[i][1] += m[j] * dy * inv3;
            f[i][2] += m[j] * dz * inv3;
        }
    }
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..7 {
        for d in 0..3 {
            let rel = q[i][d] - cm[d];
            num += m[i] * f[i][d] * rel;
            den += m[i] * rel * rel;
        }
    }
    let lam = num / den;
    let mut max_err = 0.0f64;
    for i in 0..7 {
        for d in 0..3 {
            let e = (f[i][d] - lam * (q[i][d] - cm[d])).abs();
            if e > max_err {
                max_err = e;
            }
        }
    }
    (max_err, lam)
}

/// ============================================================================
/// SUBSYSTEM 1: Spatial 7-Body C_{5v} (Regular Pentagon + 2 Axial Poles)
///   Masses: (1, 1, 1, 1, 1, m6, m7)
///   Coords: regular pentagon at z=0, poles at (0,0,u) and (0,0,v) with u > v.
///   Variables: [0:u, 1:v, 2:s, 3:t, 4:w]
///     s = 1 / sqrt(1 + u^2), t = 1 / sqrt(1 + v^2), w = 1 / (u - v).
/// ============================================================================
fn solve_c5v(m6: f64, m7: f64, label: &str, expected_labeled: usize) -> usize {
    let t0 = Instant::now();
    let alpha5: f64 = (1..=4).map(|k| 0.25 / (PI * (k as f64) / 5.0).sin()).sum();
    let cap_m = 5.0 + m6 + m7;

    let p0 = poly_n::<5>(&[([0, 0, 2, 0, 0], 1.0), ([2, 0, 2, 0, 0], 1.0), ([0; 5], -1.0)]);
    let p1 = poly_n::<5>(&[([0, 0, 0, 2, 0], 1.0), ([0, 2, 0, 2, 0], 1.0), ([0; 5], -1.0)]);
    let p2 = poly_n::<5>(&[([1, 0, 0, 0, 1], 1.0), ([0, 1, 0, 0, 1], -1.0), ([0; 5], -1.0)]);

    // z-force on pentagon: M*(m6*u*s^3 + m7*v*t^3) - (alpha5 + m6*s^3 + m7*t^3)*(m6*u + m7*v) = 0
    let p3 = poly_n::<5>(&[
        ([1, 0, 3, 0, 0], cap_m * m6 - m6 * m6),
        ([0, 1, 0, 3, 0], cap_m * m7 - m7 * m7),
        ([1, 0, 0, 0, 0], -alpha5 * m6),
        ([0, 1, 0, 0, 0], -alpha5 * m7),
        ([0, 1, 3, 0, 0], -m6 * m7),
        ([1, 0, 0, 3, 0], -m6 * m7),
    ]);

    // z-force on body 6 (u > v):
    //   M*(5*u*s^3 + m7*w^2) - (alpha5 + m6*s^3 + m7*t^3)*((5 + m7)*u - m7*v) = 0
    let c_u = 5.0 + m7;
    let p4 = poly_n::<5>(&[
        ([1, 0, 3, 0, 0], 5.0 * cap_m - m6 * c_u),
        ([0, 0, 0, 0, 2], cap_m * m7),
        ([1, 0, 0, 0, 0], -alpha5 * c_u),
        ([0, 1, 0, 0, 0], alpha5 * m7),
        ([0, 1, 3, 0, 0], m6 * m7),
        ([1, 0, 0, 3, 0], -m7 * c_u),
        ([0, 1, 0, 3, 0], m7 * m7),
    ]);

    let sys = System::new(vec![p0, p1, p2, p3, p4]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let out = pandsysroots::solve(&sys, &opts);
    let cert = out.balls.iter().filter(|b| b.certified).count();

    let equal_poles = (m6 - m7).abs() < 1e-12;
    let mut unique: Vec<(f64, f64, f64)> = Vec::new();
    for b in &out.balls {
        if !b.certified { continue; }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) { continue; }
        let (u, v, s, t, w) = (b.center[0].re, b.center[1].re, b.center[2].re, b.center[3].re, b.center[4].re);
        if s <= 1e-4 || t <= 1e-4 || w <= 1e-4 || u - v <= 1e-4 { continue; }
        let mut coords = [[0.0; 3]; 7];
        for k in 0..5 {
            let a = 2.0 * PI * (k as f64) / 5.0;
            coords[k] = [a.cos(), a.sin(), 0.0];
        }
        coords[5] = [0.0, 0.0, u];
        coords[6] = [0.0, 0.0, v];
        let masses = [1.0, 1.0, 1.0, 1.0, 1.0, m6, m7];
        let (err21, _) = newtonian_21_err(&coords, &masses);
        if err21 > 1e-6 { continue; }
        // Canonicalize mod z -> -z
        let (cu, cv) = if equal_poles {
            if u + v >= -1e-6 { (u, v) } else { (-v, -u) }
        } else {
            (u, v)
        };
        if !unique.iter().any(|&(uu, vv, _)| (uu - cu).abs() + (vv - cv).abs() < 1e-4) {
            unique.push((cu, cv, err21));
        }
    }
    unique.sort_by(|a, b| (a.0 + a.1).abs().partial_cmp(&(b.0 + b.1).abs()).unwrap());
    let labeled: usize = if equal_poles {
        unique.iter().map(|&(u, v, _)| if (u + v).abs() < 1e-5 { 1 } else { 2 }).sum()
    } else {
        unique.len()
    };
    let max_err = unique.iter().map(|x| x.2).fold(0.0f64, f64::max);
    println!(
        "  [C5v] {:30} | cert={:3}/{:3} | classes={} labeled={}/{} | max21err={:.2e} | {:.3}s",
        label, cert, out.bound, unique.len(), labeled, expected_labeled, max_err, t0.elapsed().as_secs_f64()
    );
    for (u, v, err) in &unique {
        let tag = if equal_poles && (u + v).abs() < 1e-5 { "D5h (mult 1)" } else if equal_poles { "C5v (mult 2)" } else { "asym C5v (u>v)" };
        println!("        u={:+.8}, v={:+.8} | 21-eq err={:.2e} | {}", u, v, err, tag);
    }
    assert_eq!(labeled, expected_labeled, "C5v labeled count mismatch for {}", label);
    labeled
}

/// ============================================================================
/// SUBSYSTEM 2: Spatial 7-Body Centered D_{2h} Generalized Octahedron
///   Masses: (m1, m1, m2, m2, m3, m3, mu)
///   Coords: (+/-1,0,0), (0,+/-y,0), (0,0,+/-z), (0,0,0)
///   Variables: [0:y, 1:z, 2:u, 3:v, 4:w]
///     u = 1/sqrt(1+y^2), v = 1/sqrt(1+z^2), w = 1/sqrt(y^2+z^2).
/// ============================================================================
fn solve_centered_d2h(m1: f64, m2: f64, m3: f64, mu: f64, label: &str) -> usize {
    let t0 = Instant::now();
    let p0 = poly_n::<5>(&[([0, 0, 2, 0, 0], 1.0), ([2, 0, 2, 0, 0], 1.0), ([0; 5], -1.0)]);
    let p1 = poly_n::<5>(&[([0, 0, 0, 2, 0], 1.0), ([0, 2, 0, 2, 0], 1.0), ([0; 5], -1.0)]);
    let p2 = poly_n::<5>(&[([2, 0, 0, 0, 2], 1.0), ([0, 2, 0, 0, 2], 1.0), ([0; 5], -1.0)]);

    // (m2 + 4*mu) + 8*m1*y^3*u^3 + 8*m3*y^3*w^3 - (m1 + 4*mu + 8*m2*u^3 + 8*m3*v^3)*y^3 = 0
    let p3 = poly_n::<5>(&[
        ([0; 5], m2 + 4.0 * mu),
        ([3, 0, 3, 0, 0], 8.0 * (m1 - m2)),
        ([3, 0, 0, 0, 3], 8.0 * m3),
        ([3, 0, 0, 3, 0], -8.0 * m3),
        ([3, 0, 0, 0, 0], -(m1 + 4.0 * mu)),
    ]);
    // (m3 + 4*mu) + 8*m1*z^3*v^3 + 8*m2*z^3*w^3 - (m1 + 4*mu + 8*m2*u^3 + 8*m3*v^3)*z^3 = 0
    let p4 = poly_n::<5>(&[
        ([0; 5], m3 + 4.0 * mu),
        ([0, 3, 0, 3, 0], 8.0 * (m1 - m3)),
        ([0, 3, 0, 0, 3], 8.0 * m2),
        ([0, 3, 3, 0, 0], -8.0 * m2),
        ([0, 3, 0, 0, 0], -(m1 + 4.0 * mu)),
    ]);

    let sys = System::new(vec![p0, p1, p2, p3, p4]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let out = pandsysroots::solve(&sys, &opts);
    let cert = out.balls.iter().filter(|b| b.certified).count();

    let mut unique: Vec<(f64, f64, f64)> = Vec::new();
    for b in &out.balls {
        if !b.certified { continue; }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) { continue; }
        let (y, z, u, v, w) = (b.center[0].re, b.center[1].re, b.center[2].re, b.center[3].re, b.center[4].re);
        if y <= 1e-4 || z <= 1e-4 || u <= 1e-4 || v <= 1e-4 || w <= 1e-4 { continue; }
        let coords = [
            [1.0, 0.0, 0.0], [-1.0, 0.0, 0.0],
            [0.0, y, 0.0], [0.0, -y, 0.0],
            [0.0, 0.0, z], [0.0, 0.0, -z],
            [0.0, 0.0, 0.0],
        ];
        let masses = [m1, m1, m2, m2, m3, m3, mu];
        let (err21, _) = newtonian_21_err(&coords, &masses);
        if err21 > 1e-6 { continue; }
        if !unique.iter().any(|&(uy, uz, _)| (uy - y).abs() + (uz - z).abs() < 1e-4) {
            unique.push((y, z, err21));
        }
    }
    let max_err = unique.iter().map(|x| x.2).fold(0.0f64, f64::max);
    println!(
        "  [D2h] {:30} | cert={:3}/{:3} | real_pos={} | max21err={:.2e} | {:.3}s",
        label, cert, out.bound, unique.len(), max_err, t0.elapsed().as_secs_f64()
    );
    for (y, z, err) in &unique {
        println!("        y={:.8}, z={:.8} | 21-eq err={:.2e}", y, z, err);
    }
    assert_eq!(unique.len(), 1, "Centered D2h uniqueness check failed for {}", label);
    unique.len()
}

/// ============================================================================
/// SUBSYSTEM 3: Spatial 7-Body Centered D_{2d} Octahedron across Pitchfork m*(mu)
///   Masses: (1, 1, 1, 1, m, m, mu)
///   Coords: (+/-1, 0, zeta), (0, +/-1, -zeta), (0, 0, +/-z), (0, 0, 0)
///   Variables: [0:zeta, 1:z, 2:q, 3:s, 4:t, 5:p]
///     q = (2+4*zeta^2)^(-1/2), s = (1+(zeta-z)^2)^(-1/2), t = (1+(zeta+z)^2)^(-1/2),
///     p = (1+zeta^2)^(-1/2).
/// ============================================================================
fn solve_centered_d2d(m: f64, mu: f64, label: &str, expected_labeled: usize) -> usize {
    let t0 = Instant::now();
    let p0 = poly_n::<6>(&[([0, 0, 2, 0, 0, 0], 2.0), ([2, 0, 2, 0, 0, 0], 4.0), ([0; 6], -1.0)]);
    let p1 = poly_n::<6>(&[
        ([0, 0, 0, 2, 0, 0], 1.0), ([2, 0, 0, 2, 0, 0], 1.0),
        ([1, 1, 0, 2, 0, 0], -2.0), ([0, 2, 0, 2, 0, 0], 1.0), ([0; 6], -1.0),
    ]);
    let p2 = poly_n::<6>(&[
        ([0, 0, 0, 0, 2, 0], 1.0), ([2, 0, 0, 0, 2, 0], 1.0),
        ([1, 1, 0, 0, 2, 0], 2.0), ([0, 2, 0, 0, 2, 0], 1.0), ([0; 6], -1.0),
    ]);
    let p3_p = poly_n::<6>(&[([0, 0, 0, 0, 0, 2], 1.0), ([2, 0, 0, 0, 0, 2], 1.0), ([0; 6], -1.0)]);
    // Exact mu-independent G1: 2*zeta*q^3 - (1/4)*zeta + m*z*(t^3 - s^3) = 0
    let p4 = poly_n::<6>(&[
        ([1, 0, 3, 0, 0, 0], 2.0),
        ([1, 0, 0, 0, 0, 0], -0.25),
        ([0, 1, 0, 0, 3, 0], m),
        ([0, 1, 0, 3, 0, 0], -m),
    ]);
    // Pole z-equation: (m + 4*mu) + (8-4*m)*z^3*(s^3+t^3) + 8*zeta*z^2*(t^3-s^3) - z^3 - 8*z^3*q^3 - 4*mu*z^3*p^3 = 0
    let p5 = poly_n::<6>(&[
        ([0; 6], m + 4.0 * mu),
        ([0, 3, 0, 3, 0, 0], 8.0 - 4.0 * m),
        ([1, 2, 0, 3, 0, 0], -8.0),
        ([0, 3, 0, 0, 3, 0], 8.0 - 4.0 * m),
        ([1, 2, 0, 0, 3, 0], 8.0),
        ([0, 3, 0, 0, 0, 0], -1.0),
        ([0, 3, 3, 0, 0, 0], -8.0),
        ([0, 3, 0, 0, 0, 3], -4.0 * mu),
    ]);

    let sys = System::new(vec![p0, p1, p2, p3_p, p4, p5]);
    let mut opts = Options::default();
    opts.retries = 3;
    opts.restarts = 2;
    let out = pandsysroots::solve(&sys, &opts);
    let cert = out.balls.iter().filter(|b| b.certified).count();

    let mut unique: Vec<(f64, f64, f64)> = Vec::new();
    for b in &out.balls {
        if !b.certified { continue; }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) { continue; }
        let (zeta, z, q, s, t, p) = (
            b.center[0].re, b.center[1].re, b.center[2].re,
            b.center[3].re, b.center[4].re, b.center[5].re,
        );
        if z <= 1e-4 || q <= 1e-4 || s <= 1e-4 || t <= 1e-4 || p <= 1e-4 { continue; }
        let za = zeta.abs();
        let coords = [
            [1.0, 0.0, za], [-1.0, 0.0, za],
            [0.0, 1.0, -za], [0.0, -1.0, -za],
            [0.0, 0.0, z], [0.0, 0.0, -z],
            [0.0, 0.0, 0.0],
        ];
        let masses = [1.0, 1.0, 1.0, 1.0, m, m, mu];
        let (err21, _) = newtonian_21_err(&coords, &masses);
        if err21 > 1e-6 { continue; }
        if !unique.iter().any(|&(uz, uz5, _)| (uz - za).abs() + (uz5 - z).abs() < 1e-4) {
            unique.push((za, z, err21));
        }
    }
    unique.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    let labeled: usize = unique.iter().map(|&(za, _, _)| if za < 1e-5 { 1 } else { 2 }).sum();
    let max_err = unique.iter().map(|x| x.2).fold(0.0f64, f64::max);
    println!(
        "  [D2d] {:30} | cert={:3}/{:3} | classes={} labeled={}/{} | max21err={:.2e} | {:.3}s",
        label, cert, out.bound, unique.len(), labeled, expected_labeled, max_err, t0.elapsed().as_secs_f64()
    );
    for (za, z, err) in &unique {
        let tag = if *za < 1e-5 { "centered D4h (mult 1)" } else { "centered D2d (mult 2)" };
        println!("        zeta={:.8}, z={:.8} | 21-eq err={:.2e} | {}", za, z, err, tag);
    }
    assert_eq!(labeled, expected_labeled, "Centered D2d labeled count mismatch for {}", label);
    labeled
}

fn main() {
    println!("==========================================================================================");
    println!("SPATIAL 7-BODY CENTRAL CONFIGURATIONS: PANDSYSROOTS v0.34.0 HOMOTOPY-FREE CERTIFICATION");
    println!("(Simultaneous sweeps of the Pandrosion rectangle step and the law of residues w/o homotopy)");
    println!("==========================================================================================\n");

    println!("[1] 7-Body C_{{5v}} Pentagon + 2 Axial Poles (5-variable sparse polynomial system):");
    solve_c5v(1.15, 1.15, "m = 1.15 (above m_{C5v}*)", 1);
    solve_c5v(1.13, 1.13, "m = 1.13 (below m_{C5v}*)", 5);
    solve_c5v(1.00, 1.00, "m = 1.00 (equal masses: P01/P11/P13)", 5);
    solve_c5v(0.05, 0.05, "m = 0.05 (light poles)", 5);
    solve_c5v(0.50, 0.20, "asym (m6=0.5, m7=0.2, u>v)", 5);

    println!("\n[2] 7-Body Centered D_{{2h}} Generalized Octahedron (5-variable sparse polynomial system):");
    solve_centered_d2h(1.0, 1.0, 1.0, 1.0, "(1, 1, 1; mu=1) equal masses P07");
    solve_centered_d2h(1.0, 2.0, 5.0, 1.0, "(1, 2, 5; mu=1) unequal + center");
    solve_centered_d2h(1.0, 0.3, 0.05, 0.5, "(1, 0.3, 0.05; mu=0.5) extreme");
    solve_centered_d2h(1.0, 0.3, 0.05, 5.0, "(1, 0.3, 0.05; mu=5.0) heavy Sun");

    println!("\n[3] 7-Body Centered D_{{2d}} Octahedron at mu = 1 across Pitchfork m*(1) = 0.444375...:");
    solve_centered_d2d(1.00, 1.0, "m = 1.00, mu = 1 (equal masses P07)", 1);
    solve_centered_d2d(0.46, 1.0, "m = 0.46, mu = 1 (above m*(1))", 1);
    solve_centered_d2d(0.43, 1.0, "m = 0.43, mu = 1 (below m*(1))", 3);

    println!("\nALL 12 SPATIAL 7-BODY PANDSYSROOTS v0.34.0 BENCHMARKS CERTIFIED & PASSED!");
}
