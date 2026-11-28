import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Exact 21-Equation Newtonian 7-Body Model, Full 14-DOF Gauge Reduction, and Similarity

Formalizes the full 21 Cartesian Newtonian central-configuration equations for 7 point masses
in $\mathbb{R}^3$ (`IsNewtonian7CC`) and proves:

1. `gauge14_reconstruction_21eq`: Every collision-free zero `u : Fin 14 → ℝ` of the 14-component
   gauge-fixed equal-mass map (`q 0 = (1,0,0)`, `q 1 = (u 0, u 1, 0)`, `q 2..5` free, `q 6 = -∑ q 0..5`)
   with non-degenerate gauge anchor (`1 - q 6 0 ≠ 0` and `(1 - q 6 0)*(u 1 - q 6 1) + q 6 1*(u 0 - q 6 0) ≠ 0`)
   satisfies **all 21 Cartesian Newtonian equations** with strictly positive multiplier `λ > 0`.
2. `Strictly3D7`: Non-coplanarity via nonzero signed tetrahedron determinant `tetDet6`.
3. `AreSimilar7`: Exact 3D similarity modulo uniform scaling `s > 0`, arbitrary `O(3)` orthogonal
   isometries/translations, and arbitrary body relabelings `σ ∈ S_7`.
4. Exact 7-body centered $D_{4h}$ / $D_{2d}$ embedding on `(1, 1, 1, 1, m, m, μ)`.
-/

open scoped BigOperators

namespace Spatial7

/-! ## Section 1: Exact `invCube`, Squared Distance, and Full 21-Equation Newtonian Predicate -/

noncomputable def invCube (r2 : ℝ) : ℝ :=
  r2 ^ (-(3 : ℝ) / 2)

lemma invCube_pos {r2 : ℝ} (h : 0 < r2) : 0 < invCube r2 :=
  Real.rpow_pos_of_pos h _

lemma invCube_mul_r2_cube {r2 : ℝ} (h : 0 < r2) :
    (invCube r2) ^ 2 * r2 ^ 3 = 1 := by
  unfold invCube
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_add h]
  have h0 : -(3 : ℝ) / 2 * (2 : ℕ) + (3 : ℕ) = 0 := by norm_num
  rw [h0, Real.rpow_zero]

lemma invCube_eq_inv_sqrt_cube {r2 : ℝ} (h : 0 < r2) :
    invCube r2 = 1 / (Real.sqrt r2) ^ 3 := by
  have hs : 0 < Real.sqrt r2 := Real.sqrt_pos.mpr h
  have hsq : (Real.sqrt r2) ^ 2 = r2 := Real.sq_sqrt h.le
  have h1 : (1 / (Real.sqrt r2) ^ 3) ^ 2 * r2 ^ 3 = 1 := by
    have h1' : (1 / (Real.sqrt r2) ^ 3) ^ 2 * ((Real.sqrt r2) ^ 2) ^ 3 = 1 := by
      field_simp [hs.ne']
    rwa [hsq] at h1'
  have h2 := invCube_mul_r2_cube h
  have h3 : (invCube r2) ^ 2 = (1 / (Real.sqrt r2) ^ 3) ^ 2 := by
    have hr3 : r2 ^ 3 ≠ 0 := by positivity
    exact mul_right_cancel₀ hr3 (h2.trans h1.symm)
  have hp1 : 0 < invCube r2 := invCube_pos h
  have hp2 : 0 < 1 / (Real.sqrt r2) ^ 3 := by positivity
  nlinarith

def distSq (a b : Fin 3 → ℝ) : ℝ :=
  ∑ d : Fin 3, (a d - b d) ^ 2

lemma distSq_symm (a b : Fin 3 → ℝ) : distSq a b = distSq b a := by
  unfold distSq; refine Finset.sum_congr rfl fun d _ => by ring

lemma distSq_self (a : Fin 3 → ℝ) : distSq a a = 0 := by
  simp [distSq]

lemma distSq_nonneg (a b : Fin 3 → ℝ) : 0 ≤ distSq a b := by
  unfold distSq; exact Finset.sum_nonneg fun d _ => sq_nonneg _

def vec3 (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]

/-- Full 21-equation Cartesian Newtonian 7-body central-configuration predicate. -/
def IsNewtonian7CC (q : Fin 7 → Fin 3 → ℝ) (m : Fin 7 → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧
  (∀ i j : Fin 7, i ≠ j → 0 < distSq (q i) (q j)) ∧
  (∀ i : Fin 7, ∀ d : Fin 3,
    (∑ j : Fin 7, if j = i then 0 else m j * (q i d - q j d) * invCube (distSq (q i) (q j))) =
      lam * (q i d - (∑ k : Fin 7, m k * q k d) / (∑ k : Fin 7, m k)))

/-- Signed 6× volume of the tetrahedron spanned by 4 points in `ℝ^3`. -/
def tetDet6 (p0 p1 p2 p3 : Fin 3 → ℝ) : ℝ :=
  (p1 0 - p0 0) * ((p2 1 - p0 1) * (p3 2 - p0 2) - (p2 2 - p0 2) * (p3 1 - p0 1))
  - (p1 1 - p0 1) * ((p2 0 - p0 0) * (p3 2 - p0 2) - (p2 2 - p0 2) * (p3 0 - p0 0))
  + (p1 2 - p0 2) * ((p2 0 - p0 0) * (p3 1 - p0 1) - (p2 1 - p0 1) * (p3 0 - p0 0))

/-- A 7-body configuration is strictly 3D (non-coplanar) if 4 of its bodies span a nonzero tetrahedron volume. -/
def Strictly3D7 (q : Fin 7 → Fin 3 → ℝ) : Prop :=
  ∃ a b c d : Fin 7, tetDet6 (q a) (q b) (q c) (q d) ≠ 0

/-- If `tetDet6 ≠ 0`, no affine plane `n · p = c` (with `n ≠ 0`) can contain all 7 bodies. -/
theorem not_coplanar_of_strictly3D7 {q : Fin 7 → Fin 3 → ℝ} (h3d : Strictly3D7 q) :
    ¬ ∃ (n : Fin 3 → ℝ) (c : ℝ), (n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0) ∧
      ∀ i : Fin 7, n 0 * q i 0 + n 1 * q i 1 + n 2 * q i 2 = c := by
  rcases h3d with ⟨a, b, c, d, hdet⟩
  rintro ⟨n, val, hn, hplane⟩
  have h1 : n 0 * (q b 0 - q a 0) + n 1 * (q b 1 - q a 1) + n 2 * (q b 2 - q a 2) = 0 := by
    linarith [hplane a, hplane b]
  have h2 : n 0 * (q c 0 - q a 0) + n 1 * (q c 1 - q a 1) + n 2 * (q c 2 - q a 2) = 0 := by
    linarith [hplane a, hplane c]
  have h3 : n 0 * (q d 0 - q a 0) + n 1 * (q d 1 - q a 1) + n 2 * (q d 2 - q a 2) = 0 := by
    linarith [hplane a, hplane d]
  have hid0 : n 0 * tetDet6 (q a) (q b) (q c) (q d) = 0 := by
    unfold tetDet6
    linear_combination
      ((q c 1 - q a 1) * (q d 2 - q a 2) - (q c 2 - q a 2) * (q d 1 - q a 1)) * h1
      - ((q b 1 - q a 1) * (q d 2 - q a 2) - (q b 2 - q a 2) * (q d 1 - q a 1)) * h2
      + ((q b 1 - q a 1) * (q c 2 - q a 2) - (q b 2 - q a 2) * (q c 1 - q a 1)) * h3
  have hid1 : n 1 * tetDet6 (q a) (q b) (q c) (q d) = 0 := by
    unfold tetDet6
    linear_combination
      -((q c 0 - q a 0) * (q d 2 - q a 2) - (q c 2 - q a 2) * (q d 0 - q a 0)) * h1
      + ((q b 0 - q a 0) * (q d 2 - q a 2) - (q b 2 - q a 2) * (q d 0 - q a 0)) * h2
      - ((q b 0 - q a 0) * (q c 2 - q a 2) - (q b 2 - q a 2) * (q c 0 - q a 0)) * h3
  have hid2 : n 2 * tetDet6 (q a) (q b) (q c) (q d) = 0 := by
    unfold tetDet6
    linear_combination
      ((q c 0 - q a 0) * (q d 1 - q a 1) - (q c 1 - q a 1) * (q d 0 - q a 0)) * h1
      - ((q b 0 - q a 0) * (q d 1 - q a 1) - (q b 1 - q a 1) * (q d 0 - q a 0)) * h2
      + ((q b 0 - q a 0) * (q c 1 - q a 1) - (q b 1 - q a 1) * (q c 0 - q a 0)) * h3
  rcases hn with h0 | h1' | h2'
  · exact h0 (mul_eq_zero.mp hid0 |>.resolve_right hdet)
  · exact h1' (mul_eq_zero.mp hid1 |>.resolve_right hdet)
  · exact h2' (mul_eq_zero.mp hid2 |>.resolve_right hdet)

/-- Two 7-body 3D configurations are similar modulo uniform scaling `s > 0`, arbitrary
orthogonal isometries `O(3)` / translations, and arbitrary body relabelings `σ ∈ S_7`
if their pairwise squared distances match up to `s` and `σ`. -/
def AreSimilar7 (p q : Fin 7 → Fin 3 → ℝ) : Prop :=
  ∃ (s : ℝ) (σ : Equiv.Perm (Fin 7)), 0 < s ∧
    ∀ i j : Fin 7, distSq (p (σ i)) (p (σ j)) = s * distSq (q i) (q j)

lemma areSimilar7_symm {p q : Fin 7 → Fin 3 → ℝ} (h : AreSimilar7 p q) : AreSimilar7 q p := by
  rcases h with ⟨s, σ, hs, hd⟩
  refine ⟨s⁻¹, σ.symm, inv_pos.mpr hs, fun i j => ?_⟩
  have h1 := hd (σ.symm i) (σ.symm j)
  simp only [Equiv.apply_symm_apply] at h1
  rw [h1, inv_mul_cancel_left₀ hs.ne']

/-! ## Section 2: Full 14-DOF Equal-Mass Gauge Reduction & Exact 21-Equation Reconstruction -/

/-- Equal-mass gravitational force on body `i`, coordinate `d`. -/
noncomputable def force7 (q : Fin 7 → Fin 3 → ℝ) (i : Fin 7) (d : Fin 3) : ℝ :=
  ∑ j : Fin 7, if j = i then 0 else (q i d - q j d) * invCube (distSq (q i) (q j))

lemma sum_force7_eq_zero (q : Fin 7 → Fin 3 → ℝ) (d : Fin 3) :
    ∑ i : Fin 7, force7 q i d = 0 := by
  unfold force7
  let term : Fin 7 → Fin 7 → ℝ := fun i j =>
    if j = i then 0 else (q i d - q j d) * invCube (distSq (q i) (q j))
  have hskew : ∀ i j : Fin 7, term i j + term j i = 0 := by
    intro i j
    by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]
      ring
  have h2 : (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ i : Fin 7, ∑ j : Fin 7, term i j) = 0 := by
    calc (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ i : Fin 7, ∑ j : Fin 7, term i j)
        = (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ j : Fin 7, ∑ i : Fin 7, term i j) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 7, ∑ j : Fin 7, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hskew]
  linarith

lemma sum_torque7_eq_zero (q : Fin 7 → Fin 3 → ℝ) (a b : Fin 3) :
    ∑ i : Fin 7, (q i a * force7 q i b - q i b * force7 q i a) = 0 := by
  unfold force7
  let term : Fin 7 → Fin 7 → ℝ := fun i j =>
    if j = i then 0 else (q i a * (q i b - q j b) - q i b * (q i a - q j a)) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 7, q i a * (∑ j : Fin 7, if j = i then 0 else (q i b - q j b) * invCube (distSq (q i) (q j)))
      - q i b * (∑ j : Fin 7, if j = i then 0 else (q i a - q j a) * invCube (distSq (q i) (q j))) =
      ∑ j : Fin 7, term i j := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [term, hij]
    · simp only [term, hij, ↓reduceIte]; ring
  simp_rw [hrew]
  have hskew : ∀ i j : Fin 7, term i j + term j i = 0 := by
    intro i j
    by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]
      ring
  have h2 : (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ i : Fin 7, ∑ j : Fin 7, term i j) = 0 := by
    calc (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ i : Fin 7, ∑ j : Fin 7, term i j)
        = (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ j : Fin 7, ∑ i : Fin 7, term i j) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 7, ∑ j : Fin 7, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hskew]
  linarith

lemma sum_dot_force7_pos {q : Fin 7 → Fin 3 → ℝ}
    (hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (q i) (q j)) :
    0 < ∑ i : Fin 7, ∑ d : Fin 3, q i d * force7 q i d := by
  let term : Fin 7 → Fin 7 → ℝ := fun i j =>
    if j = i then 0 else (∑ d : Fin 3, q i d * (q i d - q j d)) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 7, ∑ d : Fin 3, q i d * force7 q i d = ∑ j : Fin 7, term i j := by
    intro i
    unfold force7
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [term, hij]
    · simp only [term, hij, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hrew]
  have hsym : ∀ i j : Fin 7, term i j + term j i =
      if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j)) := by
    intro i j
    by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]
      simp only [distSq, Fin.sum_univ_three]
      ring
  have h2 : 2 * (∑ i : Fin 7, ∑ j : Fin 7, term i j) =
      ∑ i : Fin 7, ∑ j : Fin 7, (if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j))) := by
    calc 2 * (∑ i : Fin 7, ∑ j : Fin 7, term i j)
        = (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ j : Fin 7, ∑ i : Fin 7, term i j) := by
          rw [Finset.sum_comm]; ring
      _ = ∑ i : Fin 7, ∑ j : Fin 7, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = _ := by simp_rw [hsym]
  have hnonneg : ∀ i j : Fin 7, 0 ≤ if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j)) := by
    intro i j; split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (hcf i j (Ne.symm h)).le (invCube_pos (hcf i j (Ne.symm h))).le
  have h01 : 0 < distSq (q 0) (q 1) * invCube (distSq (q 0) (q 1)) :=
    mul_pos (hcf 0 1 (by decide)) (invCube_pos (hcf 0 1 (by decide)))
  have hsum_pos : 0 < ∑ i : Fin 7, ∑ j : Fin 7,
      (if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j))) := by
    have hle1 : (if (1 : Fin 7) = 0 then 0 else distSq (q 0) (q 1) * invCube (distSq (q 0) (q 1))) ≤
        ∑ j : Fin 7, (if j = (0 : Fin 7) then 0 else distSq (q 0) (q j) * invCube (distSq (q 0) (q j))) :=
      Finset.single_le_sum (f := fun j => if j = (0 : Fin 7) then 0 else distSq (q 0) (q j) * invCube (distSq (q 0) (q j)))
        (fun j _ => hnonneg 0 j) (Finset.mem_univ 1)
    have hle2 : (∑ j : Fin 7, if j = (0 : Fin 7) then 0 else distSq (q 0) (q j) * invCube (distSq (q 0) (q j))) ≤
        ∑ i : Fin 7, ∑ j : Fin 7, if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j)) :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin 7, if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j)))
        (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j) (Finset.mem_univ 0)
    simp only [show (1 : Fin 7) ≠ 0 by decide, ↓reduceIte] at hle1
    linarith
  linarith

/-- Unpack 14 gauge-fixed coordinates `u : Fin 14 → ℝ` into 7 COM-centered 3D body positions:
- `q 0 = (1, 0, 0)`
- `q 1 = (u 0, u 1, 0)`
- `q 2 = (u 2, u 3, u 4)`, `q 3 = (u 5, u 6, u 7)`, `q 4 = (u 8, u 9, u 10)`, `q 5 = (u 11, u 12, u 13)`
- `q 6 = -(q 0 + q 1 + q 2 + q 3 + q 4 + q 5)` (center of mass vanishes identically). -/
def gauge14Pos (u : Fin 14 → ℝ) : Fin 7 → Fin 3 → ℝ
  | 0 => vec3 1 0 0
  | 1 => vec3 (u 0) (u 1) 0
  | 2 => vec3 (u 2) (u 3) (u 4)
  | 3 => vec3 (u 5) (u 6) (u 7)
  | 4 => vec3 (u 8) (u 9) (u 10)
  | 5 => vec3 (u 11) (u 12) (u 13)
  | 6 => vec3 (-(1 + u 0 + u 2 + u 5 + u 8 + u 11))
              (-(u 1 + u 3 + u 6 + u 9 + u 12))
              (-(u 4 + u 7 + u 10 + u 13))

lemma gauge14Pos_com_zero (u : Fin 14 → ℝ) (d : Fin 3) :
    ∑ i : Fin 7, gauge14Pos u i d = 0 := by
  fin_cases d <;> simp [Fin.sum_univ_seven, gauge14Pos, vec3] <;> ring

/-- Indexing of the 14 active `(body, coord)` equations in `gauge14F`. -/
def gauge14Var : Fin 14 → Fin 7 × Fin 3 :=
  ![(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2),
    (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2)]

/-- Multiplier fixed by `x`-force balance on `q 0 = (1, 0, 0)`. -/
noncomputable def gauge14Lam (u : Fin 14 → ℝ) : ℝ :=
  force7 (gauge14Pos u) 0 0

/-- The exact 14-dimensional reduced equal-mass map `gauge14F : (Fin 14 → ℝ) → (Fin 14 → ℝ)`. -/
noncomputable def gauge14F (u : Fin 14 → ℝ) (k : Fin 14) : ℝ :=
  let bd := gauge14Var k
  force7 (gauge14Pos u) bd.1 bd.2 - gauge14Lam u * gauge14Pos u bd.1 bd.2

/-- **Universal 14-to-21 Reconstruction Theorem (`gauge14_reconstruction_21eq`):**
Any collision-free zero `u : Fin 14 → ℝ` of `gauge14F` with non-degenerate gauge anchor
(`1 - q 6 0 ≠ 0` and `(1 - q 6 0) * (u 1 - q 6 1) + q 6 1 * (u 0 - q 6 0) ≠ 0`) satisfies
**all 21 Cartesian Newtonian equations** (`IsNewtonian7CC`) with strictly positive `λ > 0`. -/
theorem gauge14_reconstruction_21eq (u : Fin 14 → ℝ)
    (hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14Pos u i) (gauge14Pos u j))
    (hax : 1 - gauge14Pos u 6 0 ≠ 0)
    (hdet2 : (1 - gauge14Pos u 6 0) * (u 1 - gauge14Pos u 6 1) +
        gauge14Pos u 6 1 * (u 0 - gauge14Pos u 6 0) ≠ 0)
    (hzero : ∀ k : Fin 14, gauge14F u k = 0) :
    IsNewtonian7CC (gauge14Pos u) (fun _ => 1) (gauge14Lam u) := by
  let q := gauge14Pos u
  let lam := gauge14Lam u
  let r : Fin 7 → Fin 3 → ℝ := fun i d => force7 q i d - lam * q i d
  have hr0x : r 0 0 = 0 := by
    dsimp [r, lam, gauge14Lam, q, gauge14Pos, vec3]; ring
  have hr1x : r 1 0 = 0 := hzero 0
  have hr1y : r 1 1 = 0 := hzero 1
  have hr2 : ∀ d : Fin 3, r 2 d = 0 := fun d => by fin_cases d; exact hzero 2; exact hzero 3; exact hzero 4
  have hr3 : ∀ d : Fin 3, r 3 d = 0 := fun d => by fin_cases d; exact hzero 5; exact hzero 6; exact hzero 7
  have hr4 : ∀ d : Fin 3, r 4 d = 0 := fun d => by fin_cases d; exact hzero 8; exact hzero 9; exact hzero 10
  have hr5 : ∀ d : Fin 3, r 5 d = 0 := fun d => by fin_cases d; exact hzero 11; exact hzero 12; exact hzero 13
  -- Sum of residuals vanishes in every coordinate `d`
  have hr_sum : ∀ d : Fin 3, ∑ i : Fin 7, r i d = 0 := by
    intro d
    dsimp only [r]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_force7_eq_zero, gauge14Pos_com_zero]
    ring
  have hr6_eq : ∀ d : Fin 3, r 6 d = -(r 0 d + r 1 d) := by
    intro d
    have h := hr_sum d
    rw [Fin.sum_univ_seven, hr2 d, hr3 d, hr4 d, hr5 d] at h
    linarith
  -- Total torque of residuals vanishes: `∑ i, (q i a * r i b - q i b * r i a) = 0`
  have htorq : ∀ a b : Fin 3, ∑ i : Fin 7, (q i a * r i b - q i b * r i a) = 0 := by
    intro a b
    have h1 : ∑ i : Fin 7, (q i a * r i b - q i b * r i a) =
        ∑ i : Fin 7, (q i a * force7 q i b - q i b * force7 q i a) := by
      refine Finset.sum_congr rfl fun i _ => by dsimp only [r]; ring
    rw [h1]; exact sum_torque7_eq_zero q a b
  -- Expand torque for `(a, b) = (0, 1)`, `(0, 2)`, `(1, 2)`
  have hq0 : q 0 0 = 1 ∧ q 0 1 = 0 ∧ q 0 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hq1 : q 1 0 = u 0 ∧ q 1 1 = u 1 ∧ q 1 2 = 0 := ⟨rfl, rfl, rfl⟩
  have ht01 := htorq 0 1
  rw [Fin.sum_univ_seven, hr2 0, hr2 1, hr3 0, hr3 1, hr4 0, hr4 1, hr5 0, hr5 1,
      hr6_eq 0, hr6_eq 1, hr0x, hr1x, hr1y, hq0.1, hq0.2.1, hq1.1, hq1.2.1] at ht01
  have hr0y : r 0 1 = 0 := by
    have hmul : (1 - q 6 0) * r 0 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hax
  have ht02 := htorq 0 2
  rw [Fin.sum_univ_seven, hr2 0, hr2 2, hr3 0, hr3 2, hr4 0, hr4 2, hr5 0, hr5 2,
      hr6_eq 0, hr6_eq 2, hr0x, hr1x, hq0.1, hq0.2.2, hq1.1, hq1.2.2] at ht02
  have ht12 := htorq 1 2
  rw [Fin.sum_univ_seven, hr2 1, hr2 2, hr3 1, hr3 2, hr4 1, hr4 2, hr5 1, hr5 2,
      hr6_eq 1, hr6_eq 2, hr0y, hr1y, hq0.2.1, hq0.2.2, hq1.2.1, hq1.2.2] at ht12
  -- 2x2 linear system for `(r 0 2, r 1 2)` with determinant `hdet2 ≠ 0`!
  have hr0z : r 0 2 = 0 := by
    have hmul : ((1 - q 6 0) * (u 1 - q 6 1) + q 6 1 * (u 0 - q 6 0)) * r 0 2 = 0 := by
      linear_combination (u 1 - q 6 1) * ht02 - (u 0 - q 6 0) * ht12
    exact (mul_eq_zero.mp hmul).resolve_left hdet2
  have hr1z : r 1 2 = 0 := by
    have hmul : ((1 - q 6 0) * (u 1 - q 6 1) + q 6 1 * (u 0 - q 6 0)) * r 1 2 = 0 := by
      linear_combination q 6 1 * ht02 + (1 - q 6 0) * ht12
    exact (mul_eq_zero.mp hmul).resolve_left hdet2
  have hr_all : ∀ i : Fin 7, ∀ d : Fin 3, force7 q i d = lam * q i d := by
    intro i d
    have hri : r i d = 0 := by
      fin_cases i
      · fin_cases d; exact hr0x; exact hr0y; exact hr0z
      · fin_cases d; exact hr1x; exact hr1y; exact hr1z
      · exact hr2 d
      · exact hr3 d
      · exact hr4 d
      · exact hr5 d
      · change r 6 d = 0
        rw [hr6_eq d]
        fin_cases d
        · change -(r 0 0 + r 1 0) = 0; rw [hr0x, hr1x]; ring
        · change -(r 0 1 + r 1 1) = 0; rw [hr0y, hr1y]; ring
        · change -(r 0 2 + r 1 2) = 0; rw [hr0z, hr1z]; ring
    dsimp only [r] at hri; linarith
  -- Positivity of `lam` from `0 < ∑ i, ∑ d, q i d * force7 q i d = lam * ∑ i, ∑ d, (q i d)^2`
  have hlam_pos : 0 < lam := by
    have hdot := sum_dot_force7_pos hcf
    have hrew : ∑ i : Fin 7, ∑ d : Fin 3, q i d * force7 q i d =
        lam * ∑ i : Fin 7, ∑ d : Fin 3, (q i d) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by rw [hr_all i d]; ring
    rw [hrew] at hdot
    have hnorm_pos : 0 < ∑ i : Fin 7, ∑ d : Fin 3, (q i d) ^ 2 := by
      have h0 : (1 : ℝ) ≤ ∑ d : Fin 3, (q 0 d) ^ 2 := by
        simp [Fin.sum_univ_three, hq0.1, hq0.2.1, hq0.2.2]
      have hle : (∑ d : Fin 3, (q 0 d) ^ 2) ≤ ∑ i : Fin 7, ∑ d : Fin 3, (q i d) ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ d : Fin 3, (q i d) ^ 2)
          (fun i _ => Finset.sum_nonneg fun d _ => sq_nonneg _) (Finset.mem_univ 0)
      linarith
    exact pos_of_mul_pos_left hdot hnorm_pos.le
  refine ⟨hlam_pos, hcf, fun i d => ?_⟩
  have hcm : (∑ k : Fin 7, (1 : ℝ) * q k d) / (∑ _k : Fin 7, (1 : ℝ)) = 0 := by
    simp only [one_mul, q, gauge14Pos_com_zero, zero_div]
  rw [hcm, sub_zero]
  simpa only [force7, one_mul] using hr_all i d

/-! ## Section 3: Exact 7-Body Centered $D_{4h}$ / $D_{2d}$ Embedding on `(1, 1, 1, 1, m, m, μ)` -/

def centeredD2dPos (ζ z : ℝ) : Fin 7 → Fin 3 → ℝ
  | 0 => vec3 1 0 ζ
  | 1 => vec3 (-1) 0 ζ
  | 2 => vec3 0 1 (-ζ)
  | 3 => vec3 0 (-1) (-ζ)
  | 4 => vec3 0 0 z
  | 5 => vec3 0 0 (-z)
  | 6 => vec3 0 0 0

def centeredMass (m μ : ℝ) : Fin 7 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => m
  | 5 => m
  | 6 => μ

/-- Centered $D_{4h}$ square-bipyramid equation (`ζ = 0`) on `(1, 1, 1, 1, m, m, μ)`:
`E(m, μ, z) = (1/4 + 1/√2 + μ) + 2m(1+z^2)^(-3/2) - (m/(4z^3) + μ/z^3 + 4(1+z^2)^(-3/2)) = 0`. -/
noncomputable def centeredD4hEq (m μ z : ℝ) : ℝ :=
  (1 / 4 + 2 * invCube 2 + μ) + 2 * m * invCube (1 + z ^ 2)
    - (m / (4 * z ^ 3) + μ / z ^ 3 + 4 * invCube (1 + z ^ 2))

/-- Exact centered $D_{2d}$ transverse force equation `G1(m, ζ, z)` — identically independent of `μ`! -/
noncomputable def centeredD2dG1 (m ζ z : ℝ) : ℝ :=
  2 * ζ * invCube (2 + 4 * ζ ^ 2) - ζ / 4
    + m * z * (invCube (1 + (ζ + z) ^ 2) - invCube (1 + (ζ - z) ^ 2))

/-- Exact centered $D_{2d}$ polar force equation `G2(m, μ, ζ, z)`. -/
noncomputable def centeredD2dG2 (m μ ζ z : ℝ) : ℝ :=
  let lam := 1 / 4 + 2 * invCube (2 + 4 * ζ ^ 2) + μ * invCube (1 + ζ ^ 2)
    + m * (invCube (1 + (ζ - z) ^ 2) + invCube (1 + (ζ + z) ^ 2))
  (m / 4 + μ) / z ^ 2
    + 2 * ((z - ζ) * invCube (1 + (ζ - z) ^ 2) + (z + ζ) * invCube (1 + (ζ + z) ^ 2))
    - lam * z

/-- Exact squared distances among the 7 bodies of `centeredD2dPos ζ z`. -/
private def centeredD2dDistSqVal (ζ z : ℝ) (i j : Fin 7) : ℝ :=
  if i = j then 0
  else if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ i.val < 4 ∧ 2 ≤ j.val ∧ j.val < 4) then 4
  else if i.val < 4 ∧ j.val < 4 then 2 + 4 * ζ ^ 2
  else if (i.val < 2 ∧ j.val = 4) ∨ (j.val < 2 ∧ i.val = 4) ∨
          (2 ≤ i.val ∧ i.val < 4 ∧ j.val = 5) ∨ (2 ≤ j.val ∧ j.val < 4 ∧ i.val = 5) then 1 + (ζ - z) ^ 2
  else if (i.val < 4 ∧ (j.val = 4 ∨ j.val = 5)) ∨ (j.val < 4 ∧ (i.val = 4 ∨ i.val = 5)) then 1 + (ζ + z) ^ 2
  else if (i.val < 4 ∧ j.val = 6) ∨ (j.val < 4 ∧ i.val = 6) then 1 + ζ ^ 2
  else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 4 * z ^ 2
  else z ^ 2

private lemma centeredD2d_distSq_pos {ζ z : ℝ} (hz : 0 < z) (i j : Fin 7) (hij : i ≠ j) :
    0 < centeredD2dDistSqVal ζ z i j := by
  unfold centeredD2dDistSqVal
  rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
  split_ifs <;> positivity

private lemma centeredD2d_distSq_eq (ζ z : ℝ) (i j : Fin 7) :
    distSq (centeredD2dPos ζ z i) (centeredD2dPos ζ z j) = centeredD2dDistSqVal ζ z i j := by
  fin_cases i <;> fin_cases j <;>
    simp [distSq, centeredD2dPos, centeredD2dDistSqVal, vec3, Fin.sum_univ_three] <;>
    try ring

/-- Every centered $D_{2d}$ solution `(ζ, z)` (`z > 0`) for `(1, 1, 1, 1, m, m, μ)` (`m > 0, μ ≥ 0`)
satisfies all 21 Cartesian Newtonian equations (`IsNewtonian7CC`). -/
theorem centeredD2d_reconstruction_21eq {m μ ζ z : ℝ} (hm : 0 < m) (hμ : 0 ≤ μ) (hz : 0 < z)
    (hG1 : centeredD2dG1 m ζ z = 0) (hG2 : centeredD2dG2 m μ ζ z = 0) :
    let lam := 1 / 4 + 2 * invCube (2 + 4 * ζ ^ 2) + μ * invCube (1 + ζ ^ 2)
      + m * (invCube (1 + (ζ - z) ^ 2) + invCube (1 + (ζ + z) ^ 2))
    IsNewtonian7CC (centeredD2dPos ζ z) (centeredMass m μ) lam := by
  intro lam
  have hlam_pos : 0 < lam := by
    have h1 : 0 < invCube (2 + 4 * ζ ^ 2) := invCube_pos (by positivity)
    have h2 : 0 < invCube (1 + ζ ^ 2) := invCube_pos (by positivity)
    have h3 : 0 < invCube (1 + (ζ - z) ^ 2) := invCube_pos (by positivity)
    have h4 : 0 < invCube (1 + (ζ + z) ^ 2) := invCube_pos (by positivity)
    dsimp only [lam]; nlinarith
  have hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (centeredD2dPos ζ z i) (centeredD2dPos ζ z j) := by
    intro i j hij; rw [centeredD2d_distSq_eq]; exact centeredD2d_distSq_pos hz i j hij
  have hcm0 : ∀ d : Fin 3, (∑ k : Fin 7, centeredMass m μ k * centeredD2dPos ζ z k d) /
      (∑ k : Fin 7, centeredMass m μ k) = 0 := by
    intro d
    have hnum : ∑ k : Fin 7, centeredMass m μ k * centeredD2dPos ζ z k d = 0 := by
      fin_cases d <;> simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, vec3] <;> ring
    rw [hnum, zero_div]
  have hic4 : invCube 4 = 1 / 8 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    unfold invCube; rw [h4, ← Real.rpow_mul (by norm_num)]
    have : (2 : ℝ) * (-(3 : ℝ) / 2) = -3 := by norm_num
    rw [this]; norm_num
  have hic4z : invCube (4 * z ^ 2) = 1 / (8 * z ^ 3) := by
    have h1 : 4 * z ^ 2 = (2 * z) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    unfold invCube; rw [h1, ← Real.rpow_mul (by positivity)]
    have : (2 : ℝ) * (-(3 : ℝ) / 2) = (-3 : ℤ) := by norm_num
    rw [this, Real.rpow_intCast, zpow_neg, zpow_ofNat]; ring
  have hicz : invCube (z ^ 2) = 1 / z ^ 3 := by
    have h1 : z ^ 2 = z ^ (2 : ℝ) := by rw [Real.rpow_two]
    unfold invCube; rw [h1, ← Real.rpow_mul hz.le]
    have : (2 : ℝ) * (-(3 : ℝ) / 2) = (-3 : ℤ) := by norm_num
    rw [this, Real.rpow_intCast, zpow_neg, zpow_ofNat]; ring
  have hG1' : 2 * ζ * invCube (2 + 4 * ζ ^ 2) - ζ / 4
      + m * z * (invCube (1 + (ζ + z) ^ 2) - invCube (1 + (ζ - z) ^ 2)) = 0 := hG1
  have hG2' : (m / 4 + μ) / z ^ 2
      + 2 * ((z - ζ) * invCube (1 + (ζ - z) ^ 2) + (z + ζ) * invCube (1 + (ζ + z) ^ 2)) = lam * z := by
    unfold centeredD2dG2 at hG2; dsimp only [lam]; linarith
  refine ⟨hlam_pos, hcf, fun i d => ?_⟩
  rw [hcm0 d, sub_zero]
  simp_rw [centeredD2d_distSq_eq]
  fin_cases i <;> fin_cases d
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, hic4, lam]; ring
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, lam]; linarith
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, hic4, lam]; ring
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, lam]; linarith
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, hic4, lam]; ring
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, lam]; linarith
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, hic4, lam]; ring
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, lam]; linarith
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, hic4z, hicz]
    rw [← hG2']; field_simp [hz.ne']; ring
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, hic4z, hicz]
    have : -(lam * z) = -((m / 4 + μ) / z ^ 2 +
      2 * ((z - ζ) * invCube (1 + (ζ - z) ^ 2) + (z + ζ) * invCube (1 + (ζ + z) ^ 2))) := by linarith
    rw [this]; field_simp [hz.ne']; ring
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3]
  · simp [Fin.sum_univ_seven, centeredMass, centeredD2dPos, centeredD2dDistSqVal, vec3, hicz]

end Spatial7
