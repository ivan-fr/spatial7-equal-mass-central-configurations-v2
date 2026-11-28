import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Spatial7.NewtonianModel7

/-!
# Exact Centered-Octahedron $D_{4h}$ Family & Exact $\mu$-Parameterized $D_{4h} \to D_{2d}$ Pitchfork Curve

For the 7-body centered square bipyramid with masses `(1, 1, 1, 1, m, m, μ)` (`m > 0, μ ≥ 0`),
we formally prove:

1. `centered_regular_octahedron_is_cc`: For EVERY `μ ≥ 0`, `(m = 1, ζ = 0, z = 1)` satisfies all
   21 Cartesian Newtonian equations (`IsNewtonian7CC`).
2. `centered_d4h_exists_unique`: For EVERY `μ ≥ 0` and EVERY `m > 0`, there is a **unique** `z > 0`
   solving `centeredD4hEq m μ z = 0`, lying strictly in `(1/√3, zMaxOf μ)` with `zMaxOf μ ∈ (1, zMax0]`.
3. `centeredD2dG1_hasDerivAt_zero`: Exact analytical transverse derivative at `ζ = 0`:
     `∂(centeredD2dG1 m · z)/∂ζ |_{ζ=0} = (1/√2 - 1/4) - 6 m z^2 (1 + z^2)^(-5/2)`,
   identically independent of the central mass `μ`!
4. `centered_pitchfork_exists_unique`: For EVERY `μ ≥ 0`, there exists a **unique** pitchfork pair
   `(z*(μ), m*(μ))` on the entire ray `m ∈ (0, ∞)` where the transverse eigenvalue vanishes, with
   strict sign reversal across `m*(μ)`.
5. `centered_pitchfork_strictAnti_and_bounds`: Both `μ ↦ z*(μ)` and `μ ↦ m*(μ)` are **strictly
   decreasing** on `[0, ∞)`, satisfy the exact universal closed-form lower bounds
     `1 < z*(μ)` and `(4 - √2) / 6 < m*(μ)`
   for EVERY `μ ≥ 0`, and converge as `μ → ∞` to the exact closed-form limit `(1, (4 - √2) / 6)`!
6. `centered_pitchfork_mu1_enclosure`: At equal central mass `μ = 1`, the exact pitchfork lies in
     `z*(1) ∈ (105548/100000, 105549/100000)` and `m*(1) ∈ (44433/100000, 44444/100000)`.
-/

open scoped BigOperators
open Set Filter Topology

namespace Spatial7

/-! ## Section 1: Centered Regular Octahedron & Exact Mass Map `centeredD4hMass` -/

lemma two_mul_invCube_two : 2 * invCube 2 = 1 / Real.sqrt 2 := by
  rw [invCube_eq_inv_sqrt_cube (by norm_num : (0 : ℝ) < 2)]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs.ne']
  nlinarith

/-- For EVERY central mass `μ`, the regular centered octahedron `(m = 1, z = 1)` solves `centeredD4hEq`. -/
theorem centered_regular_octahedron_d4h (μ : ℝ) : centeredD4hEq 1 μ 1 = 0 := by
  unfold centeredD4hEq
  have h1 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h1]; ring

/-- **Theorem 1A (Centered Regular Octahedron for Every `μ ≥ 0`):**
For every `μ ≥ 0`, the centered regular octahedron `(m = 1, ζ = 0, z = 1)` satisfies all 21
Cartesian Newtonian 7-body central-configuration equations. -/
theorem centered_regular_octahedron_is_cc {μ : ℝ} (hμ : 0 ≤ μ) :
    IsNewtonian7CC (centeredD2dPos 0 1) (centeredMass 1 μ)
      (1 / 4 + 2 * invCube (2 + 4 * (0 : ℝ) ^ 2) + μ * invCube (1 + (0 : ℝ) ^ 2)
        + 1 * (invCube (1 + ((0 : ℝ) - 1) ^ 2) + invCube (1 + ((0 : ℝ) + 1) ^ 2))) := by
  refine centeredD2d_reconstruction_21eq (by norm_num) hμ (by norm_num) ?_ ?_
  · unfold centeredD2dG1
    have h1 : (1 : ℝ) + ((0 : ℝ) + 1) ^ 2 = 1 + ((0 : ℝ) - 1) ^ 2 := by ring
    rw [h1]; ring
  · unfold centeredD2dG2
    have h1 : (2 : ℝ) + 4 * (0 : ℝ) ^ 2 = 2 := by norm_num
    have h2 : (1 : ℝ) + (0 : ℝ) ^ 2 = 1 := by norm_num
    have h3 : (1 : ℝ) + ((0 : ℝ) - 1) ^ 2 = 2 := by norm_num
    have h4 : (1 : ℝ) + ((0 : ℝ) + 1) ^ 2 = 2 := by norm_num
    have hic1 : invCube 1 = 1 := by unfold invCube; simp
    rw [h1, h2, h3, h4, hic1]; ring

/-- Positive constant `α = 1/4 + 1/√2 = 1/4 + 2 * invCube 2`. -/
noncomputable def alphaSq : ℝ := 1 / 4 + 2 * invCube 2

lemma alphaSq_eq : alphaSq = 1 / 4 + 1 / Real.sqrt 2 := by
  unfold alphaSq; rw [two_mul_invCube_two]

lemma alphaSq_pos : 0 < alphaSq := by
  rw [alphaSq_eq]; positivity

/-- Numerator `N(μ, z) = 4 - α (1 + z^2)^(3/2) + μ ((1 + 1/z^2)^(3/2) - (1 + z^2)^(3/2))`. -/
noncomputable def centeredD4hNum (μ z : ℝ) : ℝ :=
  4 - alphaSq * (1 + z ^ 2) ^ ((3 : ℝ) / 2)
    + μ * ((1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) - (1 + z ^ 2) ^ ((3 : ℝ) / 2))

/-- Denominator `D(z) = 2 - (1/4) (1 + 1/z^2)^(3/2)` (independent of `μ`). -/
noncomputable def centeredD4hDen (z : ℝ) : ℝ :=
  2 - (1 / 4 : ℝ) * (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2)

/-- Exact closed-form axial mass as a function of `(μ, z)`: `m = N(μ, z) / D(z)`. -/
noncomputable def centeredD4hMass (μ z : ℝ) : ℝ :=
  centeredD4hNum μ z / centeredD4hDen z

lemma rpow_three_halves_eq_sqrt_cube {t : ℝ} (ht : 0 ≤ t) :
    t ^ ((3 : ℝ) / 2) = (Real.sqrt t) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; norm_num

lemma invCube_mul_rpow_three_halves {t : ℝ} (ht : 0 < t) :
    invCube t * t ^ ((3 : ℝ) / 2) = 1 := by
  rw [invCube_eq_inv_sqrt_cube ht, rpow_three_halves_eq_sqrt_cube ht.le]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  field_simp [hs.ne']

lemma rpow_three_halves_div_cube {z : ℝ} (hz : 0 < z) :
    (1 + z ^ 2) ^ ((3 : ℝ) / 2) / z ^ 3 = (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) := by
  have h1 : 1 + 1 / z ^ 2 = (1 + z ^ 2) / z ^ 2 := by field_simp [hz.ne']; ring
  rw [h1, Real.div_rpow (by positivity) (by positivity)]
  have hz3 : (z ^ 2) ^ ((3 : ℝ) / 2) = z ^ 3 := by
    rw [rpow_three_halves_eq_sqrt_cube (sq_nonneg z), Real.sqrt_sq hz.le]
  rw [hz3]

lemma centeredD4hEq_iff_mul {m μ z : ℝ} (hz : 0 < z) :
    centeredD4hEq m μ z = 0 ↔ m * centeredD4hDen z = centeredD4hNum μ z := by
  have h1z : 0 < 1 + z ^ 2 := by positivity
  have hpos : 0 < (1 + z ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos h1z _
  have hinv := invCube_mul_rpow_three_halves h1z
  have hdiv := rpow_three_halves_div_cube hz
  have hmul_eq : centeredD4hEq m μ z * (1 + z ^ 2) ^ ((3 : ℝ) / 2) =
      m * centeredD4hDen z - centeredD4hNum μ z := by
    unfold centeredD4hEq centeredD4hDen centeredD4hNum
    change ((alphaSq + μ) + 2 * m * invCube (1 + z ^ 2) -
      (m / (4 * z ^ 3) + μ / z ^ 3 + 4 * invCube (1 + z ^ 2))) *
      (1 + z ^ 2) ^ ((3 : ℝ) / 2) = _
    calc
      ((alphaSq + μ) + 2 * m * invCube (1 + z ^ 2) -
          (m / (4 * z ^ 3) + μ / z ^ 3 + 4 * invCube (1 + z ^ 2))) *
          (1 + z ^ 2) ^ ((3 : ℝ) / 2)
          = (alphaSq + μ) * (1 + z ^ 2) ^ ((3 : ℝ) / 2)
            + (2 * m - 4) * (invCube (1 + z ^ 2) * (1 + z ^ 2) ^ ((3 : ℝ) / 2))
            - (m / 4 + μ) * ((1 + z ^ 2) ^ ((3 : ℝ) / 2) / z ^ 3) := by ring
      _ = (alphaSq + μ) * (1 + z ^ 2) ^ ((3 : ℝ) / 2) + (2 * m - 4) * 1
            - (m / 4 + μ) * (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) := by rw [hinv, hdiv]
      _ = m * (2 - (1 / 4 : ℝ) * (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2))
            - (4 - alphaSq * (1 + z ^ 2) ^ ((3 : ℝ) / 2)
                + μ * ((1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) - (1 + z ^ 2) ^ ((3 : ℝ) / 2))) := by ring
  constructor
  · intro h
    have : m * centeredD4hDen z - centeredD4hNum μ z = 0 := by rw [← hmul_eq, h, zero_mul]
    linarith
  · intro h
    have : centeredD4hEq m μ z * (1 + z ^ 2) ^ ((3 : ℝ) / 2) = 0 := by rw [hmul_eq]; linarith
    exact (mul_eq_zero.mp this).resolve_right hpos.ne'

lemma centeredD4hDen_pos_iff {z : ℝ} (hz : 0 < z) :
    0 < centeredD4hDen z ↔ 1 / Real.sqrt 3 < z := by
  unfold centeredD4hDen
  have h1 : 0 < 1 + 1 / z ^ 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h8 : (8 : ℝ) = (4 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_sqrt_cube (by norm_num)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; norm_num
  have hiff1 : 0 < 2 - (1 / 4 : ℝ) * (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) ↔
      (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) < 4 ^ ((3 : ℝ) / 2) := by
    rw [← h8]; constructor <;> intro h <;> linarith
  rw [hiff1, Real.rpow_lt_rpow_iff h1.le (by norm_num) (by norm_num)]
  have hiff2 : 1 + 1 / z ^ 2 < 4 ↔ 1 / 3 < z ^ 2 := by
    constructor
    · intro h
      have : 1 / z ^ 2 < 3 := by linarith
      have := (div_lt_iff₀ (sq_pos_of_pos hz)).mp this
      linarith
    · intro h
      have : 1 / z ^ 2 < 3 := by rw [div_lt_iff₀ (sq_pos_of_pos hz)]; linarith
      linarith
  rw [hiff2]
  have hsq3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · intro h; by_contra hle; push Not at hle; have : z ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by nlinarith
    linarith
  · intro h; have : (1 / Real.sqrt 3) ^ 2 < z ^ 2 := by nlinarith [one_div_pos.mpr hs3]
    linarith

lemma inv_sqrt3_lt_one : 1 / Real.sqrt 3 < 1 := by
  have h3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (div_lt_one (by linarith)).mpr h3

/-- Uncentered upper height limit `zMax0 = √((4/α)^(2/3) - 1) ≈ 1.262765`. -/
noncomputable def zMax0 : ℝ :=
  Real.sqrt ((4 / alphaSq) ^ ((2 : ℝ) / 3) - 1)

lemma four_div_alphaSq_gt_one : 1 < 4 / alphaSq := by
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : alphaSq < 2 := by
    rw [alphaSq_eq]
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).mpr hsq2
    linarith
  exact (one_lt_div alphaSq_pos).mpr (by linarith)

lemma zMax0_rad_pos : 0 < (4 / alphaSq) ^ ((2 : ℝ) / 3) - 1 := by
  have h1 : (1 : ℝ) < (4 / alphaSq) ^ ((2 : ℝ) / 3) :=
    Real.one_lt_rpow four_div_alphaSq_gt_one (by norm_num)
  linarith

lemma zMax0_pos : 0 < zMax0 := Real.sqrt_pos.mpr zMax0_rad_pos

lemma one_add_zMax0_sq : 1 + zMax0 ^ 2 = (4 / alphaSq) ^ ((2 : ℝ) / 3) := by
  unfold zMax0; rw [Real.sq_sqrt zMax0_rad_pos.le]; ring

lemma centeredD4hNum_zero_zMax0 : centeredD4hNum 0 zMax0 = 0 := by
  unfold centeredD4hNum
  rw [zero_mul, add_zero, one_add_zMax0_sq,
      ← Real.rpow_mul (div_nonneg (by norm_num) alphaSq_pos.le)]
  have h1 : ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 := by norm_num
  rw [h1, Real.rpow_one]
  have ha := alphaSq_pos.ne'
  field_simp [ha]; ring

lemma centeredD4hNum_one_pos (μ : ℝ) : 0 < centeredD4hNum μ 1 := by
  unfold centeredD4hNum
  have h1 : (1 : ℝ) + 1 / (1 : ℝ) ^ 2 = 2 := by norm_num
  have h2 : (1 : ℝ) + (1 : ℝ) ^ 2 = 2 := by norm_num
  rw [h1, h2, sub_self, mul_zero, add_zero, alphaSq_eq, rpow_three_halves_eq_sqrt_cube (by norm_num)]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith
  have hcube : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by nlinarith
  rw [hcube]
  have hterm : (1 / 4 + 1 / Real.sqrt 2) * (2 * Real.sqrt 2) = Real.sqrt 2 / 2 + 2 := by
    field_simp [hs.ne']; ring
  rw [hterm]; linarith

lemma centeredD4hNum_strictAnti {μ : ℝ} (hμ : 0 ≤ μ) :
    StrictAntiOn (centeredD4hNum μ) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := mem_Ioi.mp ha
  have hb0 : 0 < b := mem_Ioi.mp hb
  unfold centeredD4hNum
  have hlt1 : 1 + a ^ 2 < 1 + b ^ 2 := by nlinarith
  have hr1 : (1 + a ^ 2) ^ ((3 : ℝ) / 2) < (1 + b ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow (by positivity) hlt1 (by norm_num)
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  have hdiv : 1 / b ^ 2 < 1 / a ^ 2 := one_div_lt_one_div_of_lt (sq_pos_of_pos ha0) hsq
  have hr2 : (1 + 1 / b ^ 2) ^ ((3 : ℝ) / 2) < (1 + 1 / a ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  nlinarith [alphaSq_pos]

lemma one_lt_zMax0 : 1 < zMax0 := by
  by_contra hle; push Not at hle
  have h1 : 0 < centeredD4hNum 0 1 := centeredD4hNum_one_pos 0
  rcases eq_or_lt_of_le hle with h | h
  · rw [← h, centeredD4hNum_zero_zMax0] at h1; exact lt_irrefl _ h1
  · have h2 : centeredD4hNum 0 1 < centeredD4hNum 0 zMax0 :=
      centeredD4hNum_strictAnti (le_refl 0) zMax0_pos (by norm_num) h
    rw [centeredD4hNum_zero_zMax0] at h2; linarith

lemma centeredD4hNum_zMax0_nonpos {μ : ℝ} (hμ : 0 ≤ μ) :
    centeredD4hNum μ zMax0 ≤ 0 := by
  have h0 := centeredD4hNum_zero_zMax0
  unfold centeredD4hNum at h0 ⊢
  rw [zero_mul, add_zero] at h0
  have hz1 : 1 < zMax0 := one_lt_zMax0
  have hinv : 1 / zMax0 ^ 2 < zMax0 ^ 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos zMax0_pos)]
    have h1 : 1 < zMax0 ^ 2 := by nlinarith
    nlinarith
  have hlt : (1 + 1 / zMax0 ^ 2) ^ ((3 : ℝ) / 2) < (1 + zMax0 ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  nlinarith

lemma continuousOn_centeredD4hNum (μ : ℝ) : ContinuousOn (centeredD4hNum μ) (Ioi 0) := by
  unfold centeredD4hNum
  have h1 : ContinuousOn (fun x : ℝ => (1 + x ^ 2) ^ ((3 : ℝ) / 2)) (Ioi 0) :=
    (continuousOn_const.add (continuousOn_id.pow 2)).rpow_const fun x _ =>
      Or.inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
  have h2 : ContinuousOn (fun x : ℝ => (1 + 1 / x ^ 2) ^ ((3 : ℝ) / 2)) (Ioi 0) :=
    (continuousOn_const.add (continuousOn_const.div (continuousOn_id.pow 2)
      fun x hx => (sq_pos_of_pos (mem_Ioi.mp hx)).ne')).rpow_const fun x hx =>
      Or.inl (by have := mem_Ioi.mp hx; positivity : (1 : ℝ) + 1 / x ^ 2 ≠ 0)
  exact (continuousOn_const.sub (continuousOn_const.mul h1)).add
    (continuousOn_const.mul (h2.sub h1))

lemma continuousOn_centeredD4hDen : ContinuousOn centeredD4hDen (Ioi 0) := by
  unfold centeredD4hDen
  refine continuousOn_const.sub (continuousOn_const.mul ?_)
  have hinv : ContinuousOn (fun x : ℝ => 1 + 1 / x ^ 2) (Ioi 0) :=
    continuousOn_const.add (continuousOn_const.div (continuousOn_id.pow 2)
      fun x hx => (sq_pos_of_pos (mem_Ioi.mp hx)).ne')
  exact hinv.rpow_const fun x hx =>
    Or.inl (by have := mem_Ioi.mp hx; positivity : (1 : ℝ) + 1 / x ^ 2 ≠ 0)

lemma exists_unique_zMaxOf {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃! z : ℝ, 0 < z ∧ centeredD4hNum μ z = 0 := by
  have hcont : ContinuousOn (centeredD4hNum μ) (Icc 1 zMax0) :=
    (continuousOn_centeredD4hNum μ).mono fun x hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1
  have h0 : (0 : ℝ) ∈ Icc (centeredD4hNum μ zMax0) (centeredD4hNum μ 1) :=
    ⟨centeredD4hNum_zMax0_nonpos hμ, (centeredD4hNum_one_pos μ).le⟩
  rcases intermediate_value_Icc' one_lt_zMax0.le hcont h0 with ⟨z, hz_icc, hzeq⟩
  refine ⟨z, ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hz_icc.1, hzeq⟩, ?_⟩
  intro w ⟨hw0, hweq⟩
  exact (centeredD4hNum_strictAnti hμ).injOn hw0 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hz_icc.1) (hweq.trans hzeq.symm)

/-- Upper height limit `zMaxOf μ ∈ (1, zMax0]` where `centeredD4hNum μ (zMaxOf μ) = 0`. -/
noncomputable def zMaxOf (μ : ℝ) : ℝ :=
  if h : 0 ≤ μ then Classical.choose (exists_unique_zMaxOf h) else zMax0

lemma zMaxOf_spec {μ : ℝ} (hμ : 0 ≤ μ) :
    1 < zMaxOf μ ∧ zMaxOf μ ≤ zMax0 ∧ centeredD4hNum μ (zMaxOf μ) = 0 := by
  have hdef : zMaxOf μ = Classical.choose (exists_unique_zMaxOf hμ) := by
    unfold zMaxOf; simp only [hμ, ↓reduceDIte]
  rw [hdef]
  set z := Classical.choose (exists_unique_zMaxOf hμ)
  have hch : 0 < z ∧ centeredD4hNum μ z = 0 := (Classical.choose_spec (exists_unique_zMaxOf hμ)).1
  have hgt1 : 1 < z := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [h] at hch; linarith [centeredD4hNum_one_pos μ]
    · have hlt : centeredD4hNum μ 1 < centeredD4hNum μ z := centeredD4hNum_strictAnti hμ hch.1 (by norm_num) h
      linarith [centeredD4hNum_one_pos μ, hch.2]
  have hle_z0 : z ≤ zMax0 := by
    by_contra hgt; push Not at hgt
    have hlt : centeredD4hNum μ z < centeredD4hNum μ zMax0 := centeredD4hNum_strictAnti hμ zMax0_pos hch.1 hgt
    linarith [centeredD4hNum_zMax0_nonpos hμ, hch.2]
  exact ⟨hgt1, hle_z0, hch.2⟩

lemma centeredD4hNum_pos_iff {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 < z) :
    0 < centeredD4hNum μ z ↔ z < zMaxOf μ := by
  have ⟨hgt1, _, hzero⟩ := zMaxOf_spec hμ
  have hzm_pos : 0 < zMaxOf μ := lt_trans (by norm_num) hgt1
  constructor
  · intro hpos
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have hlt : centeredD4hNum μ z < centeredD4hNum μ (zMaxOf μ) := centeredD4hNum_strictAnti hμ hzm_pos hz hgt
      linarith
  · intro hlt
    have hgt : centeredD4hNum μ (zMaxOf μ) < centeredD4hNum μ z := centeredD4hNum_strictAnti hμ hz hzm_pos hlt
    linarith

lemma centeredD4hDen_strictMono : StrictMonoOn centeredD4hDen (Ioi 0) := by
  intro a ha b hb hab
  unfold centeredD4hDen
  have ha0 : 0 < a := mem_Ioi.mp ha
  have hb0 : 0 < b := mem_Ioi.mp hb
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  have hdiv : 1 / b ^ 2 < 1 / a ^ 2 := one_div_lt_one_div_of_lt (sq_pos_of_pos ha0) hsq
  have hr : (1 + 1 / b ^ 2) ^ ((3 : ℝ) / 2) < (1 + 1 / a ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  linarith

lemma centeredD4hMass_one (μ : ℝ) : centeredD4hMass μ 1 = 1 := by
  have hD : 0 < centeredD4hDen 1 := (centeredD4hDen_pos_iff (by norm_num)).mpr inv_sqrt3_lt_one
  have heq := (centeredD4hEq_iff_mul (by norm_num : (0 : ℝ) < 1)).mp (centered_regular_octahedron_d4h μ)
  unfold centeredD4hMass; rw [div_eq_iff hD.ne']; linarith

lemma centeredD4hMass_strictAnti {μ : ℝ} (hμ : 0 ≤ μ) :
    StrictAntiOn (centeredD4hMass μ) (Ioo (1 / Real.sqrt 3) (zMaxOf μ)) := by
  intro a ha b hb hab
  have ha0 : 0 < a := lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) ha.1
  have hb0 : 0 < b := lt_trans ha0 hab
  have hNa : 0 < centeredD4hNum μ a := (centeredD4hNum_pos_iff hμ ha0).mpr ha.2
  have hNb : 0 < centeredD4hNum μ b := (centeredD4hNum_pos_iff hμ hb0).mpr hb.2
  have hDa : 0 < centeredD4hDen a := (centeredD4hDen_pos_iff ha0).mpr ha.1
  have hDb : 0 < centeredD4hDen b := (centeredD4hDen_pos_iff hb0).mpr hb.1
  have hNlt : centeredD4hNum μ b < centeredD4hNum μ a := centeredD4hNum_strictAnti hμ ha0 hb0 hab
  have hDlt : centeredD4hDen a < centeredD4hDen b := centeredD4hDen_strictMono ha0 hb0 hab
  unfold centeredD4hMass
  rw [div_lt_div_iff₀ hDb hDa]
  nlinarith

lemma centeredD4hMass_pos {μ z : ℝ} (hμ : 0 ≤ μ) (hz : z ∈ Ioo (1 / Real.sqrt 3) (zMaxOf μ)) :
    0 < centeredD4hMass μ z := by
  have hz0 : 0 < z := lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hz.1
  exact div_pos ((centeredD4hNum_pos_iff hμ hz0).mpr hz.2) ((centeredD4hDen_pos_iff hz0).mpr hz.1)

lemma continuousOn_centeredD4hMass {μ : ℝ} (hμ : 0 ≤ μ) :
    ContinuousOn (centeredD4hMass μ) (Ioc (1 / Real.sqrt 3) (zMaxOf μ)) := by
  have hsub : Ioc (1 / Real.sqrt 3) (zMaxOf μ) ⊆ Ioi 0 := fun x hx =>
    lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hx.1
  refine ((continuousOn_centeredD4hNum μ).mono hsub).div (continuousOn_centeredD4hDen.mono hsub) ?_
  intro x hx
  exact ((centeredD4hDen_pos_iff (hsub hx)).mpr hx.1).ne'

/-- **Theorem 1B (Global Existence & Uniqueness of the Centered $D_{4h}$ Square Bipyramid):**
For EVERY central mass `μ ≥ 0` and EVERY positive axial mass `m > 0`, there exists a **unique**
`z > 0` satisfying `centeredD4hEq m μ z = 0`, and it lies strictly in `(1/√3, zMaxOf μ)`. -/
theorem centered_d4h_exists_unique {m μ : ℝ} (hm : 0 < m) (hμ : 0 ≤ μ) :
    ∃! z : ℝ, 0 < z ∧ centeredD4hEq m μ z = 0 := by
  have ⟨hzm_gt1, _, hzm_zero⟩ := zMaxOf_spec hμ
  have hzm_pos : 0 < zMaxOf μ := lt_trans (by norm_num) hzm_gt1
  have h13_pos : (0 : ℝ) < 1 / Real.sqrt 3 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h13_lt_zm : 1 / Real.sqrt 3 < zMaxOf μ := lt_trans inv_sqrt3_lt_one hzm_gt1
  have hrange : ∀ z : ℝ, 0 < z → centeredD4hEq m μ z = 0 → z ∈ Ioo (1 / Real.sqrt 3) (zMaxOf μ) := by
    intro z hz heq
    have hmul := (centeredD4hEq_iff_mul hz).mp heq
    have hDpos : 0 < centeredD4hDen z := by
      by_contra hle; push Not at hle
      have hNle : centeredD4hNum μ z ≤ 0 := by nlinarith
      have hzge : zMaxOf μ ≤ z := not_lt.mp fun hlt => by linarith [(centeredD4hNum_pos_iff hμ hz).mpr hlt]
      have h13 : 1 / Real.sqrt 3 < z := lt_of_lt_of_le h13_lt_zm hzge
      linarith [(centeredD4hDen_pos_iff hz).mpr h13]
    exact ⟨(centeredD4hDen_pos_iff hz).mp hDpos, (centeredD4hNum_pos_iff hμ hz).mp (by nlinarith)⟩
  let g : ℝ → ℝ := fun z => m * centeredD4hDen z - centeredD4hNum μ z
  have hcont_g : ContinuousOn g (Icc (1 / Real.sqrt 3) (zMaxOf μ)) := by
    have hsub : Icc (1 / Real.sqrt 3) (zMaxOf μ) ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le h13_pos hx.1
    exact (continuousOn_const.mul (continuousOn_centeredD4hDen.mono hsub)).sub
      ((continuousOn_centeredD4hNum μ).mono hsub)
  have hg_lo : g (1 / Real.sqrt 3) < 0 := by
    dsimp [g]
    have hD0 : centeredD4hDen (1 / Real.sqrt 3) = 0 := by
      unfold centeredD4hDen
      have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq]
      have h4 : (1 : ℝ) + 1 / (1 / 3) = 4 := by norm_num
      rw [h4, rpow_three_halves_eq_sqrt_cube (by norm_num)]
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs4]; norm_num
    have hNpos : 0 < centeredD4hNum μ (1 / Real.sqrt 3) := (centeredD4hNum_pos_iff hμ h13_pos).mpr h13_lt_zm
    rw [hD0]; linarith
  have hg_hi : 0 < g (zMaxOf μ) := by
    dsimp [g]; rw [hzm_zero]
    have hDpos : 0 < centeredD4hDen (zMaxOf μ) := (centeredD4hDen_pos_iff hzm_pos).mpr h13_lt_zm
    nlinarith
  rcases intermediate_value_Icc h13_lt_zm.le hcont_g ⟨hg_lo.le, hg_hi.le⟩ with ⟨z, hz_icc, hgz⟩
  have hz_pos : 0 < z := lt_of_lt_of_le h13_pos hz_icc.1
  have heq : centeredD4hEq m μ z = 0 := (centeredD4hEq_iff_mul hz_pos).mpr (by dsimp [g] at hgz; linarith)
  refine ⟨z, ⟨hz_pos, heq⟩, ?_⟩
  intro w ⟨hw_pos, hweq⟩
  have hz_ioo := hrange z hz_pos heq
  have hw_ioo := hrange w hw_pos hweq
  have hDz : 0 < centeredD4hDen z := (centeredD4hDen_pos_iff hz_pos).mpr hz_ioo.1
  have hDw : 0 < centeredD4hDen w := (centeredD4hDen_pos_iff hw_pos).mpr hw_ioo.1
  have hMz : centeredD4hMass μ z = m := by
    unfold centeredD4hMass; rw [div_eq_iff hDz.ne']; exact ((centeredD4hEq_iff_mul hz_pos).mp heq).symm
  have hMw : centeredD4hMass μ w = m := by
    unfold centeredD4hMass; rw [div_eq_iff hDw.ne']; exact ((centeredD4hEq_iff_mul hw_pos).mp hweq).symm
  exact (centeredD4hMass_strictAnti hμ).injOn hw_ioo hz_ioo (hMw.trans hMz.symm)

/-! ## Section 2: Exact $\mu$-Independent Transverse Derivative & Exact Pitchfork Curve `(z*(μ), m*(μ))` -/

/-- Exact transverse stability eigenvalue along the centered $D_{4h}$ branch (identically independent of `μ`!):
`centeredTransverseDeriv m z = (1/√2 - 1/4) - 6 m z^2 (1 + z^2)^(-5/2)`. -/
noncomputable def centeredTransverseDeriv (m z : ℝ) : ℝ :=
  (2 * invCube 2 - 1 / 4) - 6 * m * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2)

/-- **Theorem 1C (Exact $\mu$-Independent Transverse Derivative at `ζ = 0`):** -/
theorem centeredD2dG1_hasDerivAt_zero (m z : ℝ) :
    HasDerivAt (fun ζ => centeredD2dG1 m ζ z) (centeredTransverseDeriv m z) 0 := by
  unfold centeredD2dG1 centeredTransverseDeriv
  have h1z : (0 : ℝ) < 1 + z ^ 2 := by positivity
  have hsq0 : HasDerivAt (fun ζ : ℝ => ζ ^ 2) 0 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).pow 2).congr_deriv ?_; norm_num
  have hq : HasDerivAt (fun ζ : ℝ => 2 + 4 * ζ ^ 2) 0 0 := by
    refine ((hsq0.const_mul (4 : ℝ)).const_add (2 : ℝ)).congr_deriv ?_; ring
  have hq_ic : HasDerivAt (fun ζ : ℝ => invCube (2 + 4 * ζ ^ 2)) 0 0 := by
    have hcomp := hq.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by norm_num))
    change HasDerivAt (fun ζ : ℝ => invCube (2 + 4 * ζ ^ 2)) _ 0 at hcomp
    refine hcomp.congr_deriv ?_; ring
  have ht1 : HasDerivAt (fun ζ : ℝ => 2 * ζ * invCube (2 + 4 * ζ ^ 2)) (2 * invCube 2) 0 := by
    have h2z : HasDerivAt (fun ζ : ℝ => 2 * ζ) 2 0 := by
      refine ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).congr_deriv ?_; ring
    refine (h2z.mul hq_ic).congr_deriv ?_
    have h20 : (2 : ℝ) + 4 * (0 : ℝ) ^ 2 = 2 := by norm_num
    rw [h20]; ring
  have ht2 : HasDerivAt (fun ζ : ℝ => ζ / 4) (1 / 4) 0 :=
    (hasDerivAt_id (0 : ℝ)).div_const (4 : ℝ)
  have hp_add : HasDerivAt (fun ζ : ℝ => 1 + (ζ + z) ^ 2) (2 * z) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).add_const z).pow 2).const_add (1 : ℝ)).congr_deriv ?_
    simp only [id_eq]; ring
  have hp_sub : HasDerivAt (fun ζ : ℝ => 1 + (ζ - z) ^ 2) (-2 * z) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).sub_const z).pow 2).const_add (1 : ℝ)).congr_deriv ?_
    simp only [id_eq]; ring
  have hic_add : HasDerivAt (fun ζ : ℝ => invCube (1 + (ζ + z) ^ 2))
      (-(3 : ℝ) / 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) * (2 * z)) 0 := by
    have hcomp := hp_add.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by positivity))
    change HasDerivAt (fun ζ : ℝ => invCube (1 + (ζ + z) ^ 2)) _ 0 at hcomp
    refine hcomp.congr_deriv ?_
    have h1 : (1 : ℝ) + ((0 : ℝ) + z) ^ 2 = 1 + z ^ 2 := by ring
    have h2 : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
    rw [h1, h2]; ring
  have hic_sub : HasDerivAt (fun ζ : ℝ => invCube (1 + (ζ - z) ^ 2))
      (-(3 : ℝ) / 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) * (-2 * z)) 0 := by
    have hcomp := hp_sub.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by positivity))
    change HasDerivAt (fun ζ : ℝ => invCube (1 + (ζ - z) ^ 2)) _ 0 at hcomp
    refine hcomp.congr_deriv ?_
    have h1 : (1 : ℝ) + ((0 : ℝ) - z) ^ 2 = 1 + z ^ 2 := by ring
    have h2 : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
    rw [h1, h2]; ring
  have ht3 : HasDerivAt (fun ζ : ℝ => m * z * (invCube (1 + (ζ + z) ^ 2) - invCube (1 + (ζ - z) ^ 2)))
      (-(6 * m * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2))) 0 := by
    refine ((hic_add.sub hic_sub).const_mul (m * z)).congr_deriv ?_; ring
  refine ((ht1.sub ht2).add ht3).congr_deriv ?_; ring

noncomputable def centeredPitchforkFn (μ z : ℝ) : ℝ :=
  centeredTransverseDeriv (centeredD4hMass μ z) z

lemma rpow_neg52_eq {t : ℝ} (ht : 0 < t) :
    t ^ (-(5 : ℝ) / 2) = 1 / (t ^ 2 * Real.sqrt t) := by
  rw [Real.sqrt_eq_rpow, show t ^ 2 * t ^ ((1 : ℝ) / 2) = t ^ ((5 : ℝ) / 2) by
    rw [show t ^ 2 = t ^ (2 : ℝ) from (Real.rpow_natCast t 2).symm, ← Real.rpow_add ht]; norm_num]
  rw [one_div, ← Real.rpow_neg ht.le]
  congr 1; ring

lemma sqrt_bounds {x lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hl : lo ^ 2 < x) (hu : x < hi ^ 2) : lo < Real.sqrt x ∧ Real.sqrt x < hi := by
  have hx : 0 < x := lt_of_le_of_lt (sq_nonneg lo) hl
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  constructor <;> nlinarith

lemma sqrt2_bounds : (14142135 / 10000000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14142136 / 10000000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma transverseConst_pos : 0 < 2 * invCube 2 - 1 / 4 := by
  rw [two_mul_invCube_two]
  have ⟨_, hs2_hi⟩ := sqrt2_bounds
  have : 1 / 4 < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith
  linarith

/-- `z ↦ z^2 (1 + z^2)^(-5/2)` is strictly decreasing on `[1, ∞)`. -/
lemma bump_strictAnti_on_ge_one :
    StrictAntiOn (fun z : ℝ => z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2)) (Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := mem_Ici.mp ha
  have hb1 : 1 ≤ b := mem_Ici.mp hb
  have h1a : 0 < 1 + a ^ 2 := by positivity
  have h1b : 0 < 1 + b ^ 2 := by positivity
  dsimp only
  rw [rpow_neg52_eq h1a, rpow_neg52_eq h1b]
  have hsa : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr h1a
  have hsb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr h1b
  rw [mul_one_div, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  set A := a ^ 2
  set B := b ^ 2
  have hA1 : 1 ≤ A := by nlinarith
  have hAB : A < B := by nlinarith
  have hB1 : 1 < B := by linarith
  have hpoly : B ^ 2 * (1 + A) ^ 5 < A ^ 2 * (1 + B) ^ 5 := by
    have hfac : A ^ 2 * (1 + B) ^ 5 - B ^ 2 * (1 + A) ^ 5 =
        (B - A) * (5 * A * B * (2 * A * B - 1)
          + (A + B) * (5 * A ^ 2 * B ^ 2 - 1)
          + A ^ 2 * B ^ 2 * (A ^ 2 + A * B + B ^ 2)) := by ring
    have hAB1 : 1 < A * B := by nlinarith
    have h1 : 0 < 5 * A * B * (2 * A * B - 1) := by
      have : 0 < 2 * A * B - 1 := by linarith
      positivity
    have h2 : 0 < (A + B) * (5 * A ^ 2 * B ^ 2 - 1) := by
      have : 1 < A ^ 2 * B ^ 2 := by nlinarith
      have : 0 < 5 * A ^ 2 * B ^ 2 - 1 := by linarith
      positivity
    have h3 : 0 < A ^ 2 * B ^ 2 * (A ^ 2 + A * B + B ^ 2) := by positivity
    nlinarith
  have hsq_lhs : (b ^ 2 * ((1 + a ^ 2) ^ 2 * Real.sqrt (1 + a ^ 2))) ^ 2 = B ^ 2 * (1 + A) ^ 5 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1a.le]; ring
  have hsq_rhs : (a ^ 2 * ((1 + b ^ 2) ^ 2 * Real.sqrt (1 + b ^ 2))) ^ 2 = A ^ 2 * (1 + B) ^ 5 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1b.le]; ring
  have hpos_l : 0 < b ^ 2 * ((1 + a ^ 2) ^ 2 * Real.sqrt (1 + a ^ 2)) := by positivity
  have hpos_r : 0 < a ^ 2 * ((1 + b ^ 2) ^ 2 * Real.sqrt (1 + b ^ 2)) := by positivity
  nlinarith

lemma centeredPitchforkFn_neg_on_le_one {μ z : ℝ} (hμ : 0 ≤ μ)
    (hlo : 1 / Real.sqrt 3 < z) (hhi : z ≤ 1) :
    centeredPitchforkFn μ z < 0 := by
  have ⟨hzm_gt1, _, _⟩ := zMaxOf_spec hμ
  have hz_ioo : z ∈ Ioo (1 / Real.sqrt 3) (zMaxOf μ) := ⟨hlo, lt_of_le_of_lt hhi hzm_gt1⟩
  have h1_ioo : (1 : ℝ) ∈ Ioo (1 / Real.sqrt 3) (zMaxOf μ) := ⟨inv_sqrt3_lt_one, hzm_gt1⟩
  have hm_ge1 : 1 ≤ centeredD4hMass μ z := by
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · rw [centeredD4hMass_one]
    · rw [← centeredD4hMass_one μ]; exact (centeredD4hMass_strictAnti hμ hz_ioo h1_ioo hlt).le
  have hz0 : 0 < z := lt_trans (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hlo
  have h1z : 0 < 1 + z ^ 2 := by positivity
  have hz2_gt : 1 / 3 < z ^ 2 := by
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [one_div_pos.mpr hs3]
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hconst_lt : 2 * invCube 2 - 1 / 4 < 46 / 100 := by
    rw [two_mul_invCube_two]
    have : 1 / Real.sqrt 2 < 71 / 100 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hbump : 5 / 10 < 6 * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) := by
    rw [rpow_neg52_eq h1z]
    have hs : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.mpr h1z
    rw [mul_one_div, lt_div_iff₀ (by positivity)]
    by_cases hhalf : (1 / 2 : ℝ) ≤ z ^ 2
    · have hle2 : 1 + z ^ 2 ≤ 2 := by nlinarith
      have hsle : Real.sqrt (1 + z ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hle2
      nlinarith
    · push Not at hhalf
      have hle32 : 1 + z ^ 2 < 3 / 2 := by linarith
      have hsle : Real.sqrt (1 + z ^ 2) < 5 / 4 := by
        have hsq : (Real.sqrt (1 + z ^ 2)) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt h1z.le
        nlinarith
      nlinarith
  unfold centeredPitchforkFn centeredTransverseDeriv
  have h6 : 6 * 1 * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) ≤
      6 * centeredD4hMass μ z * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) := by
    have hpos : 0 ≤ 6 * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2) := by positivity
    nlinarith
  linarith

lemma centeredPitchforkFn_strictMono_on_ge_one {μ : ℝ} (hμ : 0 ≤ μ) :
    StrictMonoOn (centeredPitchforkFn μ) (Ico 1 (zMaxOf μ)) := by
  intro a ha b hb hab
  have ha_ioo : a ∈ Ioo (1 / Real.sqrt 3) (zMaxOf μ) := ⟨lt_of_lt_of_le inv_sqrt3_lt_one ha.1, ha.2⟩
  have hb_ioo : b ∈ Ioo (1 / Real.sqrt 3) (zMaxOf μ) := ⟨lt_of_lt_of_le inv_sqrt3_lt_one hb.1, hb.2⟩
  have hMa : 0 < centeredD4hMass μ a := centeredD4hMass_pos hμ ha_ioo
  have hMb : 0 < centeredD4hMass μ b := centeredD4hMass_pos hμ hb_ioo
  have hMlt : centeredD4hMass μ b < centeredD4hMass μ a := centeredD4hMass_strictAnti hμ ha_ioo hb_ioo hab
  have hblt : b ^ 2 * (1 + b ^ 2) ^ (-(5 : ℝ) / 2) < a ^ 2 * (1 + a ^ 2) ^ (-(5 : ℝ) / 2) :=
    bump_strictAnti_on_ge_one ha.1 hb.1 hab
  have hb_pos : 0 < b ^ 2 * (1 + b ^ 2) ^ (-(5 : ℝ) / 2) := by
    have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
    positivity
  unfold centeredPitchforkFn centeredTransverseDeriv
  nlinarith

/-- **Theorem 1D (Global Existence & Uniqueness of the Pitchfork `(z*(μ), m*(μ))` for Every `μ ≥ 0`):** -/
theorem centered_pitchfork_exists_unique {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧ 0 < p.2 ∧ centeredD4hEq p.2 μ p.1 = 0 ∧ centeredTransverseDeriv p.2 p.1 = 0 := by
  have ⟨hzm_gt1, _, hzm_zero⟩ := zMaxOf_spec hμ
  have hsub : Icc (1 : ℝ) (zMaxOf μ) ⊆ Ioc (1 / Real.sqrt 3) (zMaxOf μ) := fun x hx =>
    ⟨lt_of_lt_of_le inv_sqrt3_lt_one hx.1, hx.2⟩
  have hcont : ContinuousOn (centeredPitchforkFn μ) (Icc 1 (zMaxOf μ)) := by
    unfold centeredPitchforkFn centeredTransverseDeriv
    refine continuousOn_const.sub ?_
    exact ((continuousOn_const.mul ((continuousOn_centeredD4hMass hμ).mono hsub)).mul
      (continuousOn_id.pow 2)).mul
      ((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const fun x _ =>
        Or.inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0))
  have hp1 : centeredPitchforkFn μ 1 < 0 := centeredPitchforkFn_neg_on_le_one hμ inv_sqrt3_lt_one le_rfl
  have hp_zm : 0 < centeredPitchforkFn μ (zMaxOf μ) := by
    unfold centeredPitchforkFn centeredTransverseDeriv centeredD4hMass
    rw [hzm_zero, zero_div]
    simpa using transverseConst_pos
  rcases intermediate_value_Icc hzm_gt1.le hcont ⟨hp1.le, hp_zm.le⟩ with ⟨z, hz_icc, hpz⟩
  have hz_gt1 : 1 < z := lt_of_le_of_ne hz_icc.1 fun h => by rw [← h] at hpz; linarith
  have hz_lt_zm : z < zMaxOf μ := lt_of_le_of_ne hz_icc.2 fun h => by rw [h] at hpz; linarith
  have hz_ioo : z ∈ Ioo (1 / Real.sqrt 3) (zMaxOf μ) := ⟨lt_trans inv_sqrt3_lt_one hz_gt1, hz_lt_zm⟩
  have hz_pos : 0 < z := lt_trans (by norm_num) hz_gt1
  have hm_pos : 0 < centeredD4hMass μ z := centeredD4hMass_pos hμ hz_ioo
  have hDz : 0 < centeredD4hDen z := (centeredD4hDen_pos_iff hz_pos).mpr hz_ioo.1
  have heq : centeredD4hEq (centeredD4hMass μ z) μ z = 0 := by
    rw [centeredD4hEq_iff_mul hz_pos]; unfold centeredD4hMass; field_simp [hDz.ne']
  refine ⟨(z, centeredD4hMass μ z), ⟨hz_pos, hm_pos, heq, hpz⟩, ?_⟩
  rintro ⟨w, mw⟩ ⟨hw_pos, hmw_pos, hweq, hwp⟩
  dsimp only at hw_pos hmw_pos hweq hwp
  have hw_ioo : w ∈ Ioo (1 / Real.sqrt 3) (zMaxOf μ) := by
    have hmul := (centeredD4hEq_iff_mul hw_pos).mp hweq
    have hDw : 0 < centeredD4hDen w := by
      by_contra hle; push Not at hle
      have hNle : centeredD4hNum μ w ≤ 0 := by nlinarith
      have hwge : zMaxOf μ ≤ w := not_lt.mp fun hlt => by linarith [(centeredD4hNum_pos_iff hμ hw_pos).mpr hlt]
      have h13 : 1 / Real.sqrt 3 < w := lt_of_lt_of_le (lt_trans inv_sqrt3_lt_one hzm_gt1) hwge
      linarith [(centeredD4hDen_pos_iff hw_pos).mpr h13]
    exact ⟨(centeredD4hDen_pos_iff hw_pos).mp hDw, (centeredD4hNum_pos_iff hμ hw_pos).mp (by nlinarith)⟩
  have hDw : 0 < centeredD4hDen w := (centeredD4hDen_pos_iff hw_pos).mpr hw_ioo.1
  have hmw_eq : mw = centeredD4hMass μ w := by
    unfold centeredD4hMass; rw [eq_div_iff hDw.ne']; exact (centeredD4hEq_iff_mul hw_pos).mp hweq
  subst hmw_eq
  have hw_ge1 : 1 ≤ w := by
    by_contra hlt; push Not at hlt
    have hneg := centeredPitchforkFn_neg_on_le_one hμ hw_ioo.1 hlt.le
    unfold centeredPitchforkFn at hneg; linarith
  have hw_eq_z : w = z :=
    (centeredPitchforkFn_strictMono_on_ge_one hμ).injOn ⟨hw_ge1, hw_ioo.2⟩ ⟨hz_gt1.le, hz_lt_zm⟩
      (hwp.trans hpz.symm)
  subst hw_eq_z; rfl

/-- The exact pitchfork height `z*(μ)` and critical axial mass `m*(μ)` for `μ ≥ 0`. -/
noncomputable def pitchforkZ (μ : ℝ) : ℝ :=
  if h : 0 ≤ μ then (Classical.choose (centered_pitchfork_exists_unique h)).1 else 1

noncomputable def pitchforkM (μ : ℝ) : ℝ :=
  if h : 0 ≤ μ then (Classical.choose (centered_pitchfork_exists_unique h)).2 else 1

lemma pitchforkZM_spec {μ : ℝ} (hμ : 0 ≤ μ) :
    1 < pitchforkZ μ ∧ pitchforkZ μ < zMaxOf μ ∧ 0 < pitchforkM μ ∧
    pitchforkM μ = centeredD4hMass μ (pitchforkZ μ) ∧
    centeredD4hEq (pitchforkM μ) μ (pitchforkZ μ) = 0 ∧
    centeredTransverseDeriv (pitchforkM μ) (pitchforkZ μ) = 0 := by
  have hZ : pitchforkZ μ = (Classical.choose (centered_pitchfork_exists_unique hμ)).1 := dif_pos hμ
  have hM : pitchforkM μ = (Classical.choose (centered_pitchfork_exists_unique hμ)).2 := dif_pos hμ
  rw [hZ, hM]
  set p := Classical.choose (centered_pitchfork_exists_unique hμ)
  have hp := (Classical.choose_spec (centered_pitchfork_exists_unique hμ)).1
  have ⟨hzm_gt1, _, _⟩ := zMaxOf_spec hμ
  have hp_ioo : p.1 ∈ Ioo (1 / Real.sqrt 3) (zMaxOf μ) := by
    have hmul := (centeredD4hEq_iff_mul hp.1).mp hp.2.2.1
    have hD : 0 < centeredD4hDen p.1 := by
      by_contra hle; push Not at hle
      have hNle : centeredD4hNum μ p.1 ≤ 0 := by nlinarith [hp.2.1]
      have hge : zMaxOf μ ≤ p.1 := not_lt.mp fun hlt => by linarith [(centeredD4hNum_pos_iff hμ hp.1).mpr hlt]
      have h13 : 1 / Real.sqrt 3 < p.1 := lt_of_lt_of_le (lt_trans inv_sqrt3_lt_one hzm_gt1) hge
      linarith [(centeredD4hDen_pos_iff hp.1).mpr h13]
    exact ⟨(centeredD4hDen_pos_iff hp.1).mp hD, (centeredD4hNum_pos_iff hμ hp.1).mp (by nlinarith [hp.2.1])⟩
  have hD : 0 < centeredD4hDen p.1 := (centeredD4hDen_pos_iff hp.1).mpr hp_ioo.1
  have hMeq : p.2 = centeredD4hMass μ p.1 := by
    unfold centeredD4hMass; rw [eq_div_iff hD.ne']; exact (centeredD4hEq_iff_mul hp.1).mp hp.2.2.1
  have hgt1 : 1 < p.1 := by
    by_contra hle; push Not at hle
    have hneg := centeredPitchforkFn_neg_on_le_one hμ hp_ioo.1 hle
    unfold centeredPitchforkFn at hneg; rw [← hMeq] at hneg; linarith [hp.2.2.2]
  exact ⟨hgt1, hp_ioo.2, hp.2.1, hMeq, hp.2.2.1, hp.2.2.2⟩

lemma pitchforkM_eq_formula {μ : ℝ} (hμ : 0 ≤ μ) :
    pitchforkM μ = (2 * invCube 2 - 1 / 4) /
      (6 * (pitchforkZ μ) ^ 2 * (1 + (pitchforkZ μ) ^ 2) ^ (-(5 : ℝ) / 2)) := by
  have ⟨hgt1, _, _, _, _, htr⟩ := pitchforkZM_spec hμ
  have hz0 : 0 < pitchforkZ μ := lt_trans (by norm_num) hgt1
  have hden : 0 < 6 * (pitchforkZ μ) ^ 2 * (1 + (pitchforkZ μ) ^ 2) ^ (-(5 : ℝ) / 2) := by positivity
  unfold centeredTransverseDeriv at htr
  rw [eq_div_iff hden.ne']; linarith

lemma limit_mass_formula :
    (2 * invCube 2 - 1 / 4) / (6 * (1 : ℝ) ^ 2 * (1 + (1 : ℝ) ^ 2) ^ (-(5 : ℝ) / 2)) =
      (4 - Real.sqrt 2) / 6 := by
  rw [two_mul_invCube_two]
  have h2 : (1 : ℝ) + (1 : ℝ) ^ 2 = 2 := by norm_num
  rw [h2, rpow_neg52_eq (by norm_num : (0 : ℝ) < 2)]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs.ne']
  nlinarith

/-- **Theorem 1E (Strict Monotonicity, Universal Closed-Form Lower Bounds & Exact `μ → ∞` Limit):**
On `[0, ∞)`:
1. Both `μ ↦ pitchforkZ μ` and `μ ↦ pitchforkM μ` are **strictly decreasing**.
2. For EVERY `μ ≥ 0`, `1 < pitchforkZ μ` and `(4 - √2) / 6 < pitchforkM μ`.
3. As `μ → ∞`, `pitchforkZ μ → 1` and `pitchforkM μ → (4 - √2) / 6`! -/
theorem centered_pitchfork_strictAnti_and_bounds :
    StrictAntiOn pitchforkZ (Ici 0) ∧
    StrictAntiOn pitchforkM (Ici 0) ∧
    (∀ μ ≥ 0, 1 < pitchforkZ μ ∧ (4 - Real.sqrt 2) / 6 < pitchforkM μ) ∧
    Tendsto pitchforkZ atTop (nhds 1) ∧
    Tendsto pitchforkM atTop (nhds ((4 - Real.sqrt 2) / 6)) := by
  have hZ_anti : StrictAntiOn pitchforkZ (Ici 0) := by
    intro μ1 hμ1 μ2 hμ2 hlt
    have ⟨hz1_gt1, hz1_lt, _, hm1_eq, _, htr1⟩ := pitchforkZM_spec (mem_Ici.mp hμ1)
    have ⟨hz2_gt1, hz2_lt, _, hm2_eq, _, htr2⟩ := pitchforkZM_spec (mem_Ici.mp hμ2)
    by_cases hcmp : pitchforkZ μ1 < zMaxOf μ2
    · -- Compare `centeredPitchforkFn μ2` at `pitchforkZ μ2` vs `pitchforkZ μ1`
      have hdiff_neg : (1 + 1 / (pitchforkZ μ1) ^ 2) ^ ((3 : ℝ) / 2) -
          (1 + (pitchforkZ μ1) ^ 2) ^ ((3 : ℝ) / 2) < 0 := by
        have hinv : 1 / (pitchforkZ μ1) ^ 2 < (pitchforkZ μ1) ^ 2 := by
          rw [div_lt_iff₀ (sq_pos_of_pos (lt_trans (by norm_num) hz1_gt1))]
          have : 1 < (pitchforkZ μ1) ^ 2 := by nlinarith
          nlinarith
        have := Real.rpow_lt_rpow (by positivity) (show 1 + 1 / (pitchforkZ μ1) ^ 2 < 1 + (pitchforkZ μ1) ^ 2 by linarith)
          (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)
        linarith
      have hNlt : centeredD4hNum μ2 (pitchforkZ μ1) < centeredD4hNum μ1 (pitchforkZ μ1) := by
        unfold centeredD4hNum; nlinarith
      have hDpos : 0 < centeredD4hDen (pitchforkZ μ1) :=
        (centeredD4hDen_pos_iff (lt_trans (by norm_num) hz1_gt1)).mpr (lt_trans inv_sqrt3_lt_one hz1_gt1)
      have hMlt : centeredD4hMass μ2 (pitchforkZ μ1) < centeredD4hMass μ1 (pitchforkZ μ1) := by
        unfold centeredD4hMass; exact div_lt_div_of_pos_right hNlt hDpos
      have hpos_pf : 0 < centeredPitchforkFn μ2 (pitchforkZ μ1) := by
        have hp1_zero : centeredPitchforkFn μ1 (pitchforkZ μ1) = 0 := by
          unfold centeredPitchforkFn; rwa [← hm1_eq]
        have hbpos : 0 < 6 * (pitchforkZ μ1) ^ 2 * (1 + (pitchforkZ μ1) ^ 2) ^ (-(5 : ℝ) / 2) := by
          have : 0 < pitchforkZ μ1 := lt_trans (by norm_num) hz1_gt1
          positivity
        unfold centeredPitchforkFn centeredTransverseDeriv at hp1_zero ⊢
        nlinarith
      have hp2_zero : centeredPitchforkFn μ2 (pitchforkZ μ2) = 0 := by
        unfold centeredPitchforkFn; rwa [← hm2_eq]
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h | h
      · rw [← h] at hp2_zero; linarith
      · have := centeredPitchforkFn_strictMono_on_ge_one (mem_Ici.mp hμ2)
          ⟨hz1_gt1.le, hcmp⟩ ⟨hz2_gt1.le, hz2_lt⟩ h
        linarith
    · push Not at hcmp
      exact lt_of_lt_of_le hz2_lt hcmp
  have hM_anti : StrictAntiOn pitchforkM (Ici 0) := by
    intro μ1 hμ1 μ2 hμ2 hlt
    have hZlt : pitchforkZ μ2 < pitchforkZ μ1 := hZ_anti hμ1 hμ2 hlt
    have ⟨hz1_gt1, _, _, _, _, _⟩ := pitchforkZM_spec (mem_Ici.mp hμ1)
    have ⟨hz2_gt1, _, _, _, _, _⟩ := pitchforkZM_spec (mem_Ici.mp hμ2)
    rw [pitchforkM_eq_formula (mem_Ici.mp hμ1), pitchforkM_eq_formula (mem_Ici.mp hμ2)]
    have hblt := bump_strictAnti_on_ge_one hz2_gt1.le hz1_gt1.le hZlt
    have hb1_pos : 0 < (pitchforkZ μ1) ^ 2 * (1 + (pitchforkZ μ1) ^ 2) ^ (-(5 : ℝ) / 2) := by
      have : 0 < pitchforkZ μ1 := lt_trans (by norm_num) hz1_gt1; positivity
    exact div_lt_div_of_pos_left transverseConst_pos (by positivity) (by nlinarith)
  have hbounds : ∀ μ ≥ 0, 1 < pitchforkZ μ ∧ (4 - Real.sqrt 2) / 6 < pitchforkM μ := by
    intro μ hμ
    have ⟨hz_gt1, _, _, _, _, _⟩ := pitchforkZM_spec hμ
    refine ⟨hz_gt1, ?_⟩
    rw [← limit_mass_formula, pitchforkM_eq_formula hμ]
    have hblt := bump_strictAnti_on_ge_one (by simp : (1 : ℝ) ∈ Ici 1) hz_gt1.le hz_gt1
    have hb_pos : 0 < (pitchforkZ μ) ^ 2 * (1 + (pitchforkZ μ) ^ 2) ^ (-(5 : ℝ) / 2) := by
      have : 0 < pitchforkZ μ := lt_trans (by norm_num) hz_gt1; positivity
    exact div_lt_div_of_pos_left transverseConst_pos (by positivity) (by nlinarith)
  have hZ_lim : Tendsto pitchforkZ atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let zε : ℝ := 1 + ε / 2
    have hzε_gt1 : 1 < zε := by dsimp [zε]; linarith
    have hzε_pos : 0 < zε := lt_trans (by norm_num) hzε_gt1
    have hinv : 1 / zε ^ 2 < zε ^ 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hzε_pos)]
      have : 1 < zε ^ 2 := by nlinarith
      nlinarith
    let Δ : ℝ := (1 + zε ^ 2) ^ ((3 : ℝ) / 2) - (1 + 1 / zε ^ 2) ^ ((3 : ℝ) / 2)
    have hΔ_pos : 0 < Δ := by
      have := Real.rpow_lt_rpow (by positivity) (show 1 + 1 / zε ^ 2 < 1 + zε ^ 2 by linarith)
        (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)
      dsimp [Δ]; linarith
    refine ⟨max 0 (4 / Δ + 1), fun μ hμ => ?_⟩
    have hμ0 : 0 ≤ μ := le_trans (le_max_left _ _) hμ
    have hμ_big : 4 / Δ < μ := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hμ)
    have hN_neg : centeredD4hNum μ zε < 0 := by
      have h4lt : 4 < μ * Δ := (div_lt_iff₀ hΔ_pos).mp hμ_big
      have hterm : 0 < alphaSq * (1 + zε ^ 2) ^ ((3 : ℝ) / 2) :=
        mul_pos alphaSq_pos (Real.rpow_pos_of_pos (by positivity) _)
      unfold centeredD4hNum
      have hrew : μ * ((1 + 1 / zε ^ 2) ^ ((3 : ℝ) / 2) - (1 + zε ^ 2) ^ ((3 : ℝ) / 2)) = -(μ * Δ) := by
        dsimp [Δ]; ring
      linarith
    have hzm_lt : zMaxOf μ < zε := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h | h
      · rw [h] at hN_neg; linarith [(zMaxOf_spec hμ0).2.2]
      · have := (centeredD4hNum_pos_iff hμ0 hzε_pos).mpr h; linarith
    have ⟨hz_gt1, hz_lt_zm, _, _, _, _⟩ := pitchforkZM_spec hμ0
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    dsimp [zε] at hzm_lt; linarith
  have hM_lim : Tendsto pitchforkM atTop (nhds ((4 - Real.sqrt 2) / 6)) := by
    let f : ℝ → ℝ := fun z =>
      (2 * invCube 2 - 1 / 4) / (6 * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2))
    have hcont : ContinuousAt f 1 := by
      have hden_cont : ContinuousAt (fun z : ℝ => 6 * z ^ 2 * (1 + z ^ 2) ^ (-(5 : ℝ) / 2)) 1 := by
        refine (continuousAt_const.mul (continuousAt_id.pow 2)).mul ?_
        exact ((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const
          (Or.inl (by norm_num : (1 : ℝ) + (1 : ℝ) ^ 2 ≠ 0)))
      have hden_ne : (6 * (1 : ℝ) ^ 2 * (1 + (1 : ℝ) ^ 2) ^ (-(5 : ℝ) / 2)) ≠ 0 := by positivity
      exact continuousAt_const.div hden_cont hden_ne
    have hcomp : Tendsto (fun μ => f (pitchforkZ μ)) atTop (nhds (f 1)) :=
      hcont.tendsto.comp hZ_lim
    dsimp only [f] at hcomp
    rw [limit_mass_formula] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with μ hμ
    exact (pitchforkM_eq_formula hμ).symm
  exact ⟨hZ_anti, hM_anti, hbounds, hZ_lim, hM_lim⟩

/-! ## Section 3: Formal Tight Enclosure at Equal Central Mass `μ = 1` -/

lemma centered_mu1_bracket_lo :
    (105548 / 100000 : ℝ) ∈ Ioo (1 / Real.sqrt 3) (zMaxOf 1) ∧
    centeredD4hMass 1 (105548 / 100000) < 44444 / 100000 ∧
    centeredPitchforkFn 1 (105548 / 100000) < 0 := by
  let z : ℝ := 105548 / 100000
  have hz_pos : 0 < z := by norm_num [z]
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hinv2_lo : (70710675 / 100000000 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hinv2_hi : 1 / Real.sqrt 2 < 70710685 / 100000000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have ha_lo : 95710675 / 100000000 < alphaSq := by rw [alphaSq_eq]; linarith
  have ha_hi : alphaSq < 95710685 / 100000000 := by rw [alphaSq_eq]; linarith
  have ⟨hr_lo, hr_hi⟩ : (14539731 / 10000000 : ℝ) < Real.sqrt (1 + z ^ 2) ∧
      Real.sqrt (1 + z ^ 2) < 14539732 / 10000000 :=
    sqrt_bounds (by norm_num) (by norm_num) (by norm_num [z]) (by norm_num [z])
  have ⟨hq_lo, hq_hi⟩ : (13775468 / 10000000 : ℝ) < Real.sqrt (1 + 1 / z ^ 2) ∧
      Real.sqrt (1 + 1 / z ^ 2) < 13775469 / 10000000 :=
    sqrt_bounds (by norm_num) (by norm_num) (by norm_num [z]) (by norm_num [z])
  have hr3 : (1 + z ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (1 + z ^ 2)) ^ 3 :=
    rpow_three_halves_eq_sqrt_cube (by positivity)
  have hq3 : (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 :=
    rpow_three_halves_eq_sqrt_cube (by positivity)
  have hr3_lo : (3073754 / 1000000 : ℝ) < (Real.sqrt (1 + z ^ 2)) ^ 3 := by
    have := pow_lt_pow_left₀ hr_lo (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (3073754 / 1000000 : ℝ) < (14539731 / 10000000 : ℝ) ^ 3 by norm_num]
  have hr3_hi : (Real.sqrt (1 + z ^ 2)) ^ 3 < 3073756 / 1000000 := by
    have := pow_lt_pow_left₀ hr_hi (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0)
    linarith [show ((14539732 / 10000000 : ℝ)) ^ 3 < 3073756 / 1000000 by norm_num]
  have hq3_lo : (2614081 / 1000000 : ℝ) < (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 := by
    have := pow_lt_pow_left₀ hq_lo (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (2614081 / 1000000 : ℝ) < (13775468 / 10000000 : ℝ) ^ 3 by norm_num]
  have hq3_hi : (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 < 2614083 / 1000000 := by
    have := pow_lt_pow_left₀ hq_hi (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0)
    linarith [show ((13775469 / 10000000 : ℝ)) ^ 3 < 2614083 / 1000000 by norm_num]
  have hN_lo : 598410 / 1000000 < centeredD4hNum 1 z := by
    unfold centeredD4hNum; rw [hr3, hq3]; nlinarith
  have hN_hi : centeredD4hNum 1 z < 598422 / 1000000 := by
    unfold centeredD4hNum; rw [hr3, hq3]; nlinarith
  have hD_lo : 1346479 / 1000000 < centeredD4hDen z := by unfold centeredD4hDen; rw [hq3]; linarith
  have hD_hi : centeredD4hDen z < 1346480 / 1000000 := by unfold centeredD4hDen; rw [hq3]; linarith
  have hD_pos : 0 < centeredD4hDen z := lt_trans (by norm_num) hD_lo
  have hN_pos : 0 < centeredD4hNum 1 z := lt_trans (by norm_num) hN_lo
  have hM_lo : 444425 / 1000000 < centeredD4hMass 1 z := by
    unfold centeredD4hMass; rw [lt_div_iff₀ hD_pos]; linarith
  have hM_hi : centeredD4hMass 1 z < 44444 / 100000 := by
    unfold centeredD4hMass; rw [div_lt_iff₀ hD_pos]; linarith
  have hmem : z ∈ Ioo (1 / Real.sqrt 3) (zMaxOf 1) :=
    ⟨(centeredD4hDen_pos_iff hz_pos).mp hD_pos, (centeredD4hNum_pos_iff (by norm_num) hz_pos).mp hN_pos⟩
  refine ⟨hmem, hM_hi, ?_⟩
  change centeredPitchforkFn 1 z < 0
  unfold centeredPitchforkFn centeredTransverseDeriv
  rw [two_mul_invCube_two, rpow_neg52_eq (by positivity)]
  have hden_pos : 0 < (1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2) := by positivity
  have hterm_lo : 457150 / 1000000 <
      6 * centeredD4hMass 1 z * z ^ 2 * (1 / ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2))) := by
    rw [mul_one_div, lt_div_iff₀ hden_pos]
    have h1 : (457150 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2)) <
        (457150 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * (14539732 / 10000000 : ℝ)) := by nlinarith
    have h2 : (457150 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * (14539732 / 10000000 : ℝ)) <
        6 * (444425 / 1000000 : ℝ) * z ^ 2 := by norm_num [z]
    have h3 : 6 * (444425 / 1000000 : ℝ) * z ^ 2 < 6 * centeredD4hMass 1 z * z ^ 2 := by nlinarith
    linarith
  linarith

lemma centered_mu1_bracket_hi :
    (105549 / 100000 : ℝ) ∈ Ioo (1 / Real.sqrt 3) (zMaxOf 1) ∧
    44432 / 100000 < centeredD4hMass 1 (105549 / 100000) ∧
    0 < centeredPitchforkFn 1 (105549 / 100000) := by
  let z : ℝ := 105549 / 100000
  have hz_pos : 0 < z := by norm_num [z]
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hinv2_lo : (70710675 / 100000000 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hinv2_hi : 1 / Real.sqrt 2 < 70710685 / 100000000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have ha_lo : 95710675 / 100000000 < alphaSq := by rw [alphaSq_eq]; linarith
  have ha_hi : alphaSq < 95710685 / 100000000 := by rw [alphaSq_eq]; linarith
  have ⟨hr_lo, hr_hi⟩ : (14539804 / 10000000 : ℝ) < Real.sqrt (1 + z ^ 2) ∧
      Real.sqrt (1 + z ^ 2) < 14539805 / 10000000 :=
    sqrt_bounds (by norm_num) (by norm_num) (by norm_num [z]) (by norm_num [z])
  have ⟨hq_lo, hq_hi⟩ : (13775407 / 10000000 : ℝ) < Real.sqrt (1 + 1 / z ^ 2) ∧
      Real.sqrt (1 + 1 / z ^ 2) < 13775408 / 10000000 :=
    sqrt_bounds (by norm_num) (by norm_num) (by norm_num [z]) (by norm_num [z])
  have hr3 : (1 + z ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (1 + z ^ 2)) ^ 3 :=
    rpow_three_halves_eq_sqrt_cube (by positivity)
  have hq3 : (1 + 1 / z ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 :=
    rpow_three_halves_eq_sqrt_cube (by positivity)
  have hr3_lo : (3073800 / 1000000 : ℝ) < (Real.sqrt (1 + z ^ 2)) ^ 3 := by
    have := pow_lt_pow_left₀ hr_lo (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (3073800 / 1000000 : ℝ) < (14539804 / 10000000 : ℝ) ^ 3 by norm_num]
  have hr3_hi : (Real.sqrt (1 + z ^ 2)) ^ 3 < 3073802 / 1000000 := by
    have := pow_lt_pow_left₀ hr_hi (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0)
    linarith [show ((14539805 / 10000000 : ℝ)) ^ 3 < 3073802 / 1000000 by norm_num]
  have hq3_lo : (2614046 / 1000000 : ℝ) < (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 := by
    have := pow_lt_pow_left₀ hq_lo (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (2614046 / 1000000 : ℝ) < (13775407 / 10000000 : ℝ) ^ 3 by norm_num]
  have hq3_hi : (Real.sqrt (1 + 1 / z ^ 2)) ^ 3 < 2614048 / 1000000 := by
    have := pow_lt_pow_left₀ hq_hi (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0)
    linarith [show ((13775408 / 10000000 : ℝ)) ^ 3 < 2614048 / 1000000 by norm_num]
  have hN_lo : 598284 / 1000000 < centeredD4hNum 1 z := by
    unfold centeredD4hNum; rw [hr3, hq3]; nlinarith
  have hN_hi : centeredD4hNum 1 z < 598296 / 1000000 := by
    unfold centeredD4hNum; rw [hr3, hq3]; nlinarith
  have hD_lo : 1346487 / 1000000 < centeredD4hDen z := by unfold centeredD4hDen; rw [hq3]; linarith
  have hD_hi : centeredD4hDen z < 1346489 / 1000000 := by unfold centeredD4hDen; rw [hq3]; linarith
  have hD_pos : 0 < centeredD4hDen z := lt_trans (by norm_num) hD_lo
  have hN_pos : 0 < centeredD4hNum 1 z := lt_trans (by norm_num) hN_lo
  have hM_lo : 44432 / 100000 < centeredD4hMass 1 z := by
    unfold centeredD4hMass; rw [lt_div_iff₀ hD_pos]; linarith
  have hM_hi : centeredD4hMass 1 z < 444340 / 1000000 := by
    unfold centeredD4hMass; rw [div_lt_iff₀ hD_pos]; linarith
  have hmem : z ∈ Ioo (1 / Real.sqrt 3) (zMaxOf 1) :=
    ⟨(centeredD4hDen_pos_iff hz_pos).mp hD_pos, (centeredD4hNum_pos_iff (by norm_num) hz_pos).mp hN_pos⟩
  refine ⟨hmem, hM_lo, ?_⟩
  change 0 < centeredPitchforkFn 1 z
  unfold centeredPitchforkFn centeredTransverseDeriv
  rw [two_mul_invCube_two, rpow_neg52_eq (by positivity)]
  have hden_pos : 0 < (1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2) := by positivity
  have hterm_hi : 6 * centeredD4hMass 1 z * z ^ 2 * (1 / ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2))) <
      457080 / 1000000 := by
    rw [mul_one_div, div_lt_iff₀ hden_pos]
    have h1 : 6 * centeredD4hMass 1 z * z ^ 2 < 6 * (444340 / 1000000 : ℝ) * z ^ 2 := by nlinarith
    have h2 : 6 * (444340 / 1000000 : ℝ) * z ^ 2 <
        (457080 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * (14539804 / 10000000 : ℝ)) := by norm_num [z]
    have h3 : (457080 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * (14539804 / 10000000 : ℝ)) <
        (457080 / 1000000 : ℝ) * ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2)) := by nlinarith
    linarith
  linarith

/-- **Theorem 1F (Tight Formal Enclosure at Equal Central Mass `μ = 1`):**
At `μ = 1`, the unique centered-octahedron pitchfork satisfies
`105548/100000 < z*(1) < 105549/100000` and `44432/100000 < m*(1) < 44444/100000`,
with strict sign reversal of the transverse stability eigenvalue across `z*(1)`. -/
theorem centered_pitchfork_mu1_enclosure :
    105548 / 100000 < pitchforkZ 1 ∧ pitchforkZ 1 < 105549 / 100000 ∧
    44432 / 100000 < pitchforkM 1 ∧ pitchforkM 1 < 44444 / 100000 ∧
    (∀ z' ∈ Ioo (1 / Real.sqrt 3) (pitchforkZ 1), centeredPitchforkFn 1 z' < 0) ∧
    (∀ z' ∈ Ioo (pitchforkZ 1) (zMaxOf 1), 0 < centeredPitchforkFn 1 z') := by
  have ⟨hmem_lo, hMhi_lo, hp_lo⟩ := centered_mu1_bracket_lo
  have ⟨hmem_hi, hMlo_hi, hp_hi⟩ := centered_mu1_bracket_hi
  have ⟨hz_gt1, hz_lt_zm, _, hm_eq, _, htr⟩ := pitchforkZM_spec (by norm_num : (0 : ℝ) ≤ 1)
  have hp_zero : centeredPitchforkFn 1 (pitchforkZ 1) = 0 := by
    unfold centeredPitchforkFn; rwa [← hm_eq]
  have hz_gt_lo : 105548 / 100000 < pitchforkZ 1 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [h] at hp_zero; linarith
    · have := centeredPitchforkFn_strictMono_on_ge_one (by norm_num : (0 : ℝ) ≤ 1)
        ⟨hz_gt1.le, hz_lt_zm⟩ ⟨by norm_num, hmem_lo.2⟩ h
      linarith
  have hz_lt_hi : pitchforkZ 1 < 105549 / 100000 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with h | h
    · rw [← h] at hp_zero; linarith
    · have := centeredPitchforkFn_strictMono_on_ge_one (by norm_num : (0 : ℝ) ≤ 1)
        ⟨by norm_num, hmem_hi.2⟩ ⟨hz_gt1.le, hz_lt_zm⟩ h
      linarith
  have hz_ioo : pitchforkZ 1 ∈ Ioo (1 / Real.sqrt 3) (zMaxOf 1) :=
    ⟨lt_trans inv_sqrt3_lt_one hz_gt1, hz_lt_zm⟩
  have hM_lt : pitchforkM 1 < 44444 / 100000 := by
    rw [hm_eq]; exact lt_trans (centeredD4hMass_strictAnti (by norm_num) hmem_lo hz_ioo hz_gt_lo) hMhi_lo
  have hM_gt : 44432 / 100000 < pitchforkM 1 := by
    rw [hm_eq]; exact lt_trans hMlo_hi (centeredD4hMass_strictAnti (by norm_num) hz_ioo hmem_hi hz_lt_hi)
  refine ⟨hz_gt_lo, hz_lt_hi, hM_gt, hM_lt, ?_, ?_⟩
  · intro z' hz'
    by_cases hle1 : z' ≤ 1
    · exact centeredPitchforkFn_neg_on_le_one (by norm_num) hz'.1 hle1
    · push Not at hle1
      have hlt := centeredPitchforkFn_strictMono_on_ge_one (by norm_num : (0 : ℝ) ≤ 1)
        ⟨hle1.le, lt_trans hz'.2 hz_lt_zm⟩ ⟨hz_gt1.le, hz_lt_zm⟩ hz'.2
      linarith
  · intro z' hz'
    have hlt := centeredPitchforkFn_strictMono_on_ge_one (by norm_num : (0 : ℝ) ≤ 1)
      ⟨hz_gt1.le, hz_lt_zm⟩ ⟨by linarith [hz'.1], hz'.2⟩ hz'.1
    linarith

end Spatial7
