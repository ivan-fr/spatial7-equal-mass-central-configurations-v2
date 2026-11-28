import Spatial7.TwentyEqualMassCertified
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Formal Perturbation Theorem Near Equal Masses: 20,475 (mod O(3)) and 40,950 (mod SO(3))

Formalizes the perturbative lower bound near equal masses directly inside Lean 4.36.0's kernel
(zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

1. Defines exact labeled similarity relations `AreLabeledSimilarO3` (modulo uniform scaling,
   arbitrary orthogonal isometries `O(3)`, and translations, with fixed body labels) and
   `AreLabeledSimilarSO3` (proper rotations `SO(3)` preserving orientation), and proves both
   faithfully capture rigid `O(3)` / `SO(3)` similarity actions.
2. Generalizes the 14-DOF gauge model (`gauge14PosM`, `force7M`, `gauge14FM`, `gauge14JacM`)
   and exact 14-to-21 Newtonian reconstruction (`gauge14_reconstruction_21eq_M`) to arbitrary
   positive mass vectors `m : Fin 7 → ℝ`.
3. Proves a kernel-verified analytic continuation / implicit-function theorem
   (`continue_cert_near_equal_mass`) from each certified equal-mass root `C : Gauge14Cert`
   via a `(3/4)`-contractive Banach–Krawczyk fixed-point argument (`banach_krawczyk_fin_34`).
4. Certifies via fast DFS backtracking in `decide +kernel` (6,724 interval comparisons total
   across all 20 polyhedra) the exact stabilizer upper bounds `|Stab_O3(P_k)| ≤ |G_k|` and
   `|Stab_SO3(P_k)| ≤ |G_k|/2` for all `P01..P20`, using the already-certified `ndB` and
   `tetDet6Ivl` boxes.
5. Proves the main formal perturbation theorems:
   - `perturbation_20_non_similar_near_equal_mass` (≥ 20 unlabeled classes near equal masses)
   - `perturbation_20475_labeled_O3_near_equal_mass` (≥ 20,475 labeled CCs mod O(3))
   - `perturbation_40950_labeled_SO3_near_equal_mass` (≥ 40,950 labeled CCs mod SO(3))
-/

open scoped BigOperators
open Set

namespace Spatial7

/-! ## Section 1: Exact Labeled Similarity (`O(3)` and `SO(3)`) & Action Faithfulness -/

/-- Two labeled 7-body 3D configurations are similar modulo uniform scaling `s > 0`,
arbitrary orthogonal isometries `O(3)` (rotations and reflections), and translations
(with **fixed** body labels) if their pairwise squared distances match up to `s`. -/
def AreLabeledSimilarO3 (p q : Fin 7 → Fin 3 → ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ i j : Fin 7, distSq (p i) (p j) = s * distSq (q i) (q j)

/-- Two labeled 7-body 3D configurations are oriented-similar modulo uniform scaling `s > 0`,
proper rotations `SO(3)`, and translations (with **fixed** body labels) if their pairwise
squared distances scale by `s` and all signed tetrahedron volumes scale by `(√s)^3`. -/
def AreLabeledSimilarSO3 (p q : Fin 7 → Fin 3 → ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ i j : Fin 7, distSq (p i) (p j) = s * distSq (q i) (q j)) ∧
    (∀ a b c d : Fin 7,
      tetDet6 (p a) (p b) (p c) (p d) = (Real.sqrt s) ^ 3 * tetDet6 (q a) (q b) (q c) (q d))

lemma areLabeledSimilarO3_refl (q : Fin 7 → Fin 3 → ℝ) : AreLabeledSimilarO3 q q :=
  ⟨1, one_pos, fun _ _ => by simp⟩

lemma areLabeledSimilarO3_symm {p q : Fin 7 → Fin 3 → ℝ} (h : AreLabeledSimilarO3 p q) :
    AreLabeledSimilarO3 q p := by
  rcases h with ⟨s, hs, hd⟩
  exact ⟨s⁻¹, inv_pos.mpr hs, fun i j => by rw [hd i j, inv_mul_cancel_left₀ hs.ne']⟩

lemma areLabeledSimilarO3_trans {p q r : Fin 7 → Fin 3 → ℝ}
    (h1 : AreLabeledSimilarO3 p q) (h2 : AreLabeledSimilarO3 q r) :
    AreLabeledSimilarO3 p r := by
  rcases h1 with ⟨s1, hs1, hd1⟩
  rcases h2 with ⟨s2, hs2, hd2⟩
  exact ⟨s1 * s2, mul_pos hs1 hs2, fun i j => by rw [hd1 i j, hd2 i j, mul_assoc]⟩

lemma areLabeledSimilarSO3_refl (q : Fin 7 → Fin 3 → ℝ) : AreLabeledSimilarSO3 q q :=
  ⟨1, one_pos, fun _ _ => by simp, fun _ _ _ _ => by simp⟩

lemma areLabeledSimilarSO3_symm {p q : Fin 7 → Fin 3 → ℝ} (h : AreLabeledSimilarSO3 p q) :
    AreLabeledSimilarSO3 q p := by
  rcases h with ⟨s, hs, hd, ht⟩
  refine ⟨s⁻¹, inv_pos.mpr hs, fun i j => by rw [hd i j, inv_mul_cancel_left₀ hs.ne'], fun a b c d => ?_⟩
  rw [ht a b c d, Real.sqrt_inv, inv_pow]
  have hsq : (Real.sqrt s) ^ 3 ≠ 0 := by positivity
  rw [inv_mul_cancel_left₀ hsq]

lemma areLabeledSimilarSO3_trans {p q r : Fin 7 → Fin 3 → ℝ}
    (h1 : AreLabeledSimilarSO3 p q) (h2 : AreLabeledSimilarSO3 q r) :
    AreLabeledSimilarSO3 p r := by
  rcases h1 with ⟨s1, hs1, hd1, ht1⟩
  rcases h2 with ⟨s2, hs2, hd2, ht2⟩
  refine ⟨s1 * s2, mul_pos hs1 hs2, fun i j => by rw [hd1 i j, hd2 i j, mul_assoc], fun a b c d => ?_⟩
  rw [ht1 a b c d, ht2 a b c d, Real.sqrt_mul hs1.le, mul_pow, mul_assoc]

lemma areSimilar7_of_labeledO3 {p q : Fin 7 → Fin 3 → ℝ} (h : AreLabeledSimilarO3 p q) :
    AreSimilar7 p q := by
  rcases h with ⟨s, hs, hd⟩
  exact ⟨s, Equiv.refl _, hs, fun i j => hd i j⟩

lemma areLabeledSimilarO3_of_SO3 {p q : Fin 7 → Fin 3 → ℝ} (h : AreLabeledSimilarSO3 p q) :
    AreLabeledSimilarO3 p q := by
  rcases h with ⟨s, hs, hd, _⟩
  exact ⟨s, hs, hd⟩

private lemma distSq_rigid (q : Fin 7 → Fin 3 → ℝ) (c : ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (t : Fin 3 → ℝ) (i j : Fin 7) :
    distSq (fun d => c * R.mulVec (q i) d + t d) (fun d => c * R.mulVec (q j) d + t d) =
      c ^ 2 * distSq (q i) (q j) := by
  have hvec : ∀ d : Fin 3, (c * R.mulVec (q i) d + t d) - (c * R.mulVec (q j) d + t d) =
      c * R.mulVec (fun k => q i k - q j k) d := by
    intro d
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  unfold distSq
  simp_rw [hvec]
  have horth : ∀ v : Fin 3 → ℝ, ∑ d : Fin 3, (R.mulVec v d) ^ 2 = ∑ d : Fin 3, (v d) ^ 2 := by
    intro v
    have hdot : dotProduct (R.mulVec v) (R.mulVec v) = dotProduct v ((R.transpose * R).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [hR, Matrix.one_mulVec] at hdot
    simpa [dotProduct, sq] using hdot
  have hscale : ∑ d : Fin 3, (c * R.mulVec (fun k => q i k - q j k) d) ^ 2 =
      c ^ 2 * ∑ d : Fin 3, (R.mulVec (fun k => q i k - q j k) d) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  rw [hscale, horth]

/-- Faithfulness: every rigid similarity `p i = c • R(q i) + t` with `c > 0`, `R ∈ O(3)`
satisfies `AreLabeledSimilarO3 p q`. -/
theorem areLabeledSimilarO3_of_rigid (q : Fin 7 → Fin 3 → ℝ) (c : ℝ) (hc : 0 < c)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (t : Fin 3 → ℝ) :
    AreLabeledSimilarO3 (fun i d => c * R.mulVec (q i) d + t d) q :=
  ⟨c ^ 2, sq_pos_of_pos hc, fun i j => distSq_rigid q c R hR t i j⟩

/-- Faithfulness: every oriented rigid similarity `p i = c • R(q i) + t` with `c > 0`,
`R ∈ SO(3)` (`Rᵀ R = 1` and `det R = 1`) satisfies `AreLabeledSimilarSO3 p q`. -/
theorem areLabeledSimilarSO3_of_rigid (q : Fin 7 → Fin 3 → ℝ) (c : ℝ) (hc : 0 < c)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (hdet : R.det = 1) (t : Fin 3 → ℝ) :
    AreLabeledSimilarSO3 (fun i d => c * R.mulVec (q i) d + t d) q := by
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun i j => distSq_rigid q c R hR t i j, fun a b c' d => ?_⟩
  rw [Real.sqrt_sq hc.le]
  have hdet_eq : R.det =
      R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1)
      - R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0)
      + R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0) := by
    rw [Matrix.det_fin_three]; ring
  have hmul : tetDet6 (fun k => c * R.mulVec (q a) k + t k)
                      (fun k => c * R.mulVec (q b) k + t k)
                      (fun k => c * R.mulVec (q c') k + t k)
                      (fun k => c * R.mulVec (q d) k + t k) =
      c ^ 3 * (R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1)
               - R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0)
               + R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0)) *
        tetDet6 (q a) (q b) (q c') (q d) := by
    simp only [tetDet6, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [hmul, ← hdet_eq, hdet, mul_one]

/-- Permuting body labels by `σ ∈ S_7` turns a central configuration for `m ∘ σ.symm`
into a central configuration for `m`. -/
lemma isNewtonian7CC_comp_perm {q : Fin 7 → Fin 3 → ℝ} {m : Fin 7 → ℝ} {lam : ℝ}
    (σ : Equiv.Perm (Fin 7))
    (hcc : IsNewtonian7CC q (fun i => m (σ.symm i)) lam) :
    IsNewtonian7CC (fun i => q (σ i)) m lam := by
  rcases hcc with ⟨hlam, hcf, heq⟩
  refine ⟨hlam, fun i j hij => hcf (σ i) (σ j) (fun h => hij (σ.injective h)), fun i d => ?_⟩
  have hi := heq (σ i) d
  have hsum1 : (∑ j : Fin 7, if j = σ i then 0 else m (σ.symm j) * (q (σ i) d - q j d) * invCube (distSq (q (σ i)) (q j))) =
      (∑ j : Fin 7, if j = i then 0 else m j * (q (σ i) d - q (σ j) d) * invCube (distSq (q (σ i)) (q (σ j)))) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [σ.injective.eq_iff, Equiv.symm_apply_apply]
  have hsum2 : (∑ k : Fin 7, m (σ.symm k) * q k d) = ∑ k : Fin 7, m k * q (σ k) d := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hsum3 : (∑ k : Fin 7, m (σ.symm k)) = ∑ k : Fin 7, m k := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [hsum1, hsum2, hsum3] at hi
  exact hi

lemma strictly3D7_comp_perm {q : Fin 7 → Fin 3 → ℝ} (σ : Equiv.Perm (Fin 7))
    (h3d : Strictly3D7 q) : Strictly3D7 (fun i => q (σ i)) := by
  rcases h3d with ⟨a, b, c, d, hdet⟩
  exact ⟨σ.symm a, σ.symm b, σ.symm c, σ.symm d, by simpa using hdet⟩

/-! ## Section 2: `(3/4)`-Contractive Banach Engine & Weighted 14-DOF Model -/

/-- If `‖I - A * M‖_∞ ≤ 3/4`, then `M` is injective (`M v = 0 → v = 0`). -/
theorem matrix_injective_of_contraction_34 {d : ℕ}
    (A M : Fin d → Fin d → ℝ)
    (hcontr : ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j| ≤ 3 / 4)
    (v : Fin d → ℝ) (hMv : ∀ k : Fin d, ∑ j : Fin d, M k j * v j = 0) :
    v = 0 := by
  have hv_le : ∀ i : Fin d, |v i| ≤ (3 / 4 : ℝ) * dist v 0 := by
    intro i
    have h0 : ∑ k : Fin d, A i k * (∑ j : Fin d, M k j * v j) = 0 := by
      apply Finset.sum_eq_zero; intro k _; rw [hMv k, mul_zero]
    have hrew : v i = ∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j) * v j := by
      have h1 : ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * v j = v i := by simp
      have h2 : ∑ j : Fin d, (∑ k : Fin d, A i k * M k j) * v j = 0 := by
        rw [← h0]; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
      have hsub : ∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j) * v j =
          (∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * v j) -
          (∑ j : Fin d, (∑ k : Fin d, A i k * M k j) * v j) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hsub, h1, h2, sub_zero]
    rw [hrew]
    calc |∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j) * v j|
        ≤ ∑ j : Fin d, |((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j| * |v j| := by
          apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
      _ ≤ ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j| * dist v 0 := by
          apply Finset.sum_le_sum; intro j _
          have hvj : |v j| ≤ dist v 0 := by simpa using abs_sub_le_dist_pi v 0 j
          exact mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
      _ = (∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j|) * dist v 0 := by
          rw [← Finset.sum_mul]
      _ ≤ (3 / 4 : ℝ) * dist v 0 := mul_le_mul_of_nonneg_right (hcontr i) dist_nonneg
  have hdist : dist v 0 ≤ (3 / 4 : ℝ) * dist v 0 := by
    apply dist_pi_le_of_forall (by positivity)
    intro i; simpa using hv_le i
  exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

/-- `(3/4)`-contractive Newton–Banach / Krawczyk fixed-point theorem on `closedBox x0 δ`. -/
theorem banach_krawczyk_fin_34 {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (J : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (x0 : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (A B0 : Fin d → Fin d → ℝ)
    (hderiv : ∀ x ∈ closedBox x0 δ, ∀ y ∈ closedBox x0 δ, ∀ i : Fin d, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => F (fun j => x j + s * (y j - x j)) i)
        (∑ j : Fin d, J (fun j => x j + t * (y j - x j)) i j * (y j - x j)) t)
    (hcenter : ∀ i : Fin d, |∑ k : Fin d, A i k * F x0 k| ≤ δ / 4)
    (hcontr : ∀ x ∈ closedBox x0 δ, ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * J x k j| ≤ 3 / 4)
    (hinv : ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, B0 i k * A k j| ≤ 1 / 2) :
    ∃ x ∈ closedBox x0 δ, F x = 0 ∧ (∀ v : Fin d → ℝ, (∀ k : Fin d, ∑ j : Fin d, J x k j * v j = 0) → v = 0) := by
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => x i - ∑ k : Fin d, A i k * F x k
  have hlip : ∀ x ∈ closedBox x0 δ, ∀ y ∈ closedBox x0 δ, dist (T y) (T x) ≤ (3 / 4 : ℝ) * dist y x := by
    intro x hx y hy
    apply dist_pi_le_of_forall (by positivity)
    intro i
    let g : ℝ → ℝ := fun s => T (fun j => x j + s * (y j - x j)) i
    have hg0 : g 0 = T x i := by simp [g, T]
    have hg1 : g 1 = T y i := by simp [g, T]
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (∑ j : Fin d,
          ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j) *
          (y j - x j)) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ => x i + s * (y i - x i)) (y i - x i) t := by
        simpa using ((hasDerivAt_id t).mul_const (y i - x i)).const_add (x i)
      have hsum : HasDerivAt (fun s : ℝ => ∑ k : Fin d, A i k * F (fun j => x j + s * (y j - x j)) k)
          (∑ k : Fin d, A i k * ∑ j : Fin d, J (fun l => x l + t * (y l - x l)) k j * (y j - x j)) t := by
        exact HasDerivAt.fun_sum fun k _ => (hderiv x hx y hy k t ht).const_mul (A i k)
      have hsub := hlin.sub hsum
      refine hsub.congr_deriv ?_
      have h1 : y i - x i = ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * (y j - x j) := by simp
      have h2 : ∑ k : Fin d, A i k * ∑ j : Fin d, J (fun l => x l + t * (y l - x l)) k j * (y j - x j) =
          ∑ j : Fin d, (∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j) * (y j - x j) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ (3 / 4 : ℝ) * dist y x := by
      intro t ht
      rw [(hg_deriv t ht).deriv, Real.norm_eq_abs]
      have hpt : (fun l => x l + t * (y l - x l)) ∈ closedBox x0 δ :=
        closedBox_convex_seg hx hy ht.1 ht.2
      calc |∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j) * (y j - x j)|
          ≤ ∑ j : Fin d, |((if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j) * (y j - x j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j| * |y j - x j| := by
            apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
        _ ≤ ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j| * dist y x := by
            apply Finset.sum_le_sum; intro j _
            exact mul_le_mul_of_nonneg_left (abs_sub_le_dist_pi y x j) (abs_nonneg _)
        _ = (∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j|) * dist y x := by
            rw [← Finset.sum_mul]
        _ ≤ (3 / 4 : ℝ) * dist y x :=
            mul_le_mul_of_nonneg_right (hcontr _ hpt i) dist_nonneg
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hg_deriv t ht).differentiableAt)
      hg_bound (convex_Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    rw [hg1, hg0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
    exact hmvt
  have hx0_mem : x0 ∈ closedBox x0 δ := fun i => by simp [hδ.le]
  have hself : ∀ x ∈ closedBox x0 δ, T x ∈ closedBox x0 δ := by
    intro x hx i
    have h1 : |T x i - T x0 i| ≤ (3 / 4 : ℝ) * dist x x0 :=
      le_trans (abs_sub_le_dist_pi (T x) (T x0) i) (hlip x0 hx0_mem x hx)
    have hdx : dist x x0 ≤ δ := dist_pi_le_of_forall hδ.le hx
    have h2 : |T x0 i - x0 i| ≤ δ / 4 := by
      have : T x0 i - x0 i = -(∑ k : Fin d, A i k * F x0 k) := by simp [T]
      rw [this, abs_neg]; exact hcenter i
    have htri : |T x i - x0 i| ≤ |T x i - T x0 i| + |T x0 i - x0 i| := by
      have : T x i - x0 i = (T x i - T x0 i) + (T x0 i - x0 i) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  let BType := {x : Fin d → ℝ // x ∈ closedBox x0 δ}
  have _ : CompleteSpace BType := (closedBox_isClosed x0 δ).completeSpace_coe
  let Tsub : BType → BType := fun x => ⟨T x.1, hself x.1 x.2⟩
  have hcontract : ContractingWith ⟨(3 / 4 : ℝ), by norm_num⟩ Tsub := by
    refine ⟨NNReal.coe_lt_coe.mp (show ((3 / 4 : ℝ) < 1) by norm_num), ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact hlip y.1 y.2 x.1 x.2
  have hfin : edist (⟨x0, hx0_mem⟩ : BType) (Tsub ⟨x0, hx0_mem⟩) ≠ ⊤ := edist_ne_top _ _
  rcases hcontract.exists_fixedPoint ⟨x0, hx0_mem⟩ hfin with ⟨⟨xstar, hxstar_mem⟩, hfix, _, _⟩
  have hAF : ∀ i : Fin d, ∑ k : Fin d, A i k * F xstar k = 0 := by
    intro i
    have hi : T xstar i = xstar i := congrFun (congrArg Subtype.val hfix) i
    dsimp [T] at hi
    linarith
  have hFzero : F xstar = 0 := matrix_injective_of_contraction B0 A hinv (F xstar) hAF
  have hnondeg : ∀ v : Fin d → ℝ, (∀ k : Fin d, ∑ j : Fin d, J xstar k j * v j = 0) → v = 0 :=
    matrix_injective_of_contraction_34 A (J xstar) (hcontr xstar hxstar_mem)
  exact ⟨xstar, hxstar_mem, hFzero, hnondeg⟩

/-- Mass-weighted gravitational force on body `i`, coordinate `d`. -/
noncomputable def force7M (q : Fin 7 → Fin 3 → ℝ) (m : Fin 7 → ℝ) (i : Fin 7) (d : Fin 3) : ℝ :=
  ∑ j : Fin 7, if j = i then 0 else m j * (q i d - q j d) * invCube (distSq (q i) (q j))

lemma force7M_one (q : Fin 7 → Fin 3 → ℝ) (i : Fin 7) (d : Fin 3) :
    force7M q (fun _ => 1) i d = force7 q i d := by
  unfold force7M force7; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma sum_m_force7M_eq_zero (q : Fin 7 → Fin 3 → ℝ) (m : Fin 7 → ℝ) (d : Fin 3) :
    ∑ i : Fin 7, m i * force7M q m i d = 0 := by
  unfold force7M
  let term : Fin 7 → Fin 7 → ℝ := fun i j =>
    if j = i then 0 else m i * m j * (q i d - q j d) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 7, m i * (∑ j : Fin 7, if j = i then 0 else m j * (q i d - q j d) * invCube (distSq (q i) (q j))) =
      ∑ j : Fin 7, term i j := by
    intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [term, h]; ring
  simp_rw [hrew]
  have hskew : ∀ i j : Fin 7, term i j + term j i = 0 := by
    intro i j; by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]; ring
  have h2 : (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ i : Fin 7, ∑ j : Fin 7, term i j) = 0 := by
    calc (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ i : Fin 7, ∑ j : Fin 7, term i j)
        = (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ j : Fin 7, ∑ i : Fin 7, term i j) := by rw [Finset.sum_comm]
      _ = ∑ i : Fin 7, ∑ j : Fin 7, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hskew]
  linarith

lemma sum_m_torque7M_eq_zero (q : Fin 7 → Fin 3 → ℝ) (m : Fin 7 → ℝ) (a b : Fin 3) :
    ∑ i : Fin 7, m i * (q i a * force7M q m i b - q i b * force7M q m i a) = 0 := by
  unfold force7M
  let term : Fin 7 → Fin 7 → ℝ := fun i j =>
    if j = i then 0 else m i * m j * (q i a * (q i b - q j b) - q i b * (q i a - q j a)) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 7,
      m i * (q i a * (∑ j : Fin 7, if j = i then 0 else m j * (q i b - q j b) * invCube (distSq (q i) (q j)))
           - q i b * (∑ j : Fin 7, if j = i then 0 else m j * (q i a - q j a) * invCube (distSq (q i) (q j)))) =
      ∑ j : Fin 7, term i j := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [term, hij]
    · simp only [term, hij, ↓reduceIte]; ring
  simp_rw [hrew]
  have hskew : ∀ i j : Fin 7, term i j + term j i = 0 := by
    intro i j; by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]; ring
  have h2 : (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ i : Fin 7, ∑ j : Fin 7, term i j) = 0 := by
    calc (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ i : Fin 7, ∑ j : Fin 7, term i j)
        = (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ j : Fin 7, ∑ i : Fin 7, term i j) := by rw [Finset.sum_comm]
      _ = ∑ i : Fin 7, ∑ j : Fin 7, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hskew]
  linarith

lemma sum_m_dot_force7M_pos {q : Fin 7 → Fin 3 → ℝ} {m : Fin 7 → ℝ}
    (hm : ∀ i : Fin 7, 0 < m i)
    (hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (q i) (q j)) :
    0 < ∑ i : Fin 7, ∑ d : Fin 3, m i * (q i d * force7M q m i d) := by
  let term : Fin 7 → Fin 7 → ℝ := fun i j =>
    if j = i then 0 else m i * m j * (∑ d : Fin 3, q i d * (q i d - q j d)) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 7, ∑ d : Fin 3, m i * (q i d * force7M q m i d) = ∑ j : Fin 7, term i j := by
    intro i; unfold force7M
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [term, hij]
    · simp only [term, hij, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hrew]
  have hsym : ∀ i j : Fin 7, term i j + term j i =
      if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j)) := by
    intro i j; by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i), distSq, Fin.sum_univ_three]; ring
  have h2 : 2 * (∑ i : Fin 7, ∑ j : Fin 7, term i j) =
      ∑ i : Fin 7, ∑ j : Fin 7, (if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j))) := by
    calc 2 * (∑ i : Fin 7, ∑ j : Fin 7, term i j)
        = (∑ i : Fin 7, ∑ j : Fin 7, term i j) + (∑ j : Fin 7, ∑ i : Fin 7, term i j) := by rw [Finset.sum_comm]; ring
      _ = ∑ i : Fin 7, ∑ j : Fin 7, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = _ := by simp_rw [hsym]
  have hnonneg : ∀ i j : Fin 7, 0 ≤ if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j)) := by
    intro i j; split_ifs with h
    · exact le_rfl
    · have hmij : 0 < m i * m j := mul_pos (hm i) (hm j)
      have hd := hcf i j (Ne.symm h)
      have hic := invCube_pos hd
      positivity
  have h01 : 0 < m 0 * m 1 * distSq (q 0) (q 1) * invCube (distSq (q 0) (q 1)) := by
    have hm0 := hm 0; have hm1 := hm 1
    have hd := hcf 0 1 (by decide); have hic := invCube_pos hd; positivity
  have hle1 : (if (1 : Fin 7) = 0 then 0 else m 0 * m 1 * distSq (q 0) (q 1) * invCube (distSq (q 0) (q 1))) ≤
      ∑ j : Fin 7, (if j = (0 : Fin 7) then 0 else m 0 * m j * distSq (q 0) (q j) * invCube (distSq (q 0) (q j))) :=
    Finset.single_le_sum (f := fun j => if j = (0 : Fin 7) then 0 else m 0 * m j * distSq (q 0) (q j) * invCube (distSq (q 0) (q j)))
      (fun j _ => hnonneg 0 j) (Finset.mem_univ 1)
  have hle2 : (∑ j : Fin 7, if j = (0 : Fin 7) then 0 else m 0 * m j * distSq (q 0) (q j) * invCube (distSq (q 0) (q j))) ≤
      ∑ i : Fin 7, ∑ j : Fin 7, if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j)) :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin 7, if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j)))
      (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j) (Finset.mem_univ 0)
  simp only [show (1 : Fin 7) ≠ 0 by decide, ↓reduceIte] at hle1
  linarith

/-- Mass-weighted 14-DOF gauge positions with center of mass identically at the origin. -/
noncomputable def gauge14PosM (m : Fin 7 → ℝ) (u : Fin 14 → ℝ) : Fin 7 → Fin 3 → ℝ
  | 0 => vec3 1 0 0
  | 1 => vec3 (u 0) (u 1) 0
  | 2 => vec3 (u 2) (u 3) (u 4)
  | 3 => vec3 (u 5) (u 6) (u 7)
  | 4 => vec3 (u 8) (u 9) (u 10)
  | 5 => vec3 (u 11) (u 12) (u 13)
  | 6 => vec3 (-(m 0 + m 1 * u 0 + m 2 * u 2 + m 3 * u 5 + m 4 * u 8 + m 5 * u 11) / m 6)
              (-(m 1 * u 1 + m 2 * u 3 + m 3 * u 6 + m 4 * u 9 + m 5 * u 12) / m 6)
              (-(m 2 * u 4 + m 3 * u 7 + m 4 * u 10 + m 5 * u 13) / m 6)

lemma gauge14PosM_one (u : Fin 14 → ℝ) (i : Fin 7) (d : Fin 3) :
    gauge14PosM (fun _ => 1) u i d = gauge14Pos u i d := by
  fin_cases i <;> fin_cases d <;> simp [gauge14PosM, gauge14Pos, vec3] <;> ring

lemma gauge14PosM_com_zero {m : Fin 7 → ℝ} (hm6 : m 6 ≠ 0) (u : Fin 14 → ℝ) (d : Fin 3) :
    ∑ i : Fin 7, m i * gauge14PosM m u i d = 0 := by
  fin_cases d <;> simp [Fin.sum_univ_seven, gauge14PosM, vec3] <;> field_simp [hm6] <;> ring

noncomputable def gauge14LamM (m : Fin 7 → ℝ) (u : Fin 14 → ℝ) : ℝ :=
  force7M (gauge14PosM m u) m 0 0

noncomputable def gauge14FM (m : Fin 7 → ℝ) (u : Fin 14 → ℝ) (k : Fin 14) : ℝ :=
  let bd := gauge14Var k
  force7M (gauge14PosM m u) m bd.1 bd.2 - gauge14LamM m u * gauge14PosM m u bd.1 bd.2

lemma gauge14LamM_one (u : Fin 14 → ℝ) : gauge14LamM (fun _ => 1) u = gauge14Lam u := by
  unfold gauge14LamM gauge14Lam
  rw [force7M_one]
  have hpos : gauge14PosM (fun _ => 1) u = gauge14Pos u := by
    ext i d; exact gauge14PosM_one u i d
  rw [hpos]

lemma gauge14FM_one (u : Fin 14 → ℝ) (k : Fin 14) : gauge14FM (fun _ => 1) u k = gauge14F u k := by
  unfold gauge14FM gauge14F; dsimp only
  rw [force7M_one, gauge14LamM_one]
  have hpos : gauge14PosM (fun _ => 1) u = gauge14Pos u := by
    ext i d; exact gauge14PosM_one u i d
  rw [hpos]

/-- Weighted 14-to-21 Cartesian Newtonian reconstruction for arbitrary positive masses `m`. -/
theorem gauge14_reconstruction_21eq_M (m : Fin 7 → ℝ) (hm : ∀ i : Fin 7, 0 < m i) (u : Fin 14 → ℝ)
    (hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14PosM m u i) (gauge14PosM m u j))
    (hax : 1 - gauge14PosM m u 6 0 ≠ 0)
    (hdet2 : (1 - gauge14PosM m u 6 0) * (u 1 - gauge14PosM m u 6 1) +
        gauge14PosM m u 6 1 * (u 0 - gauge14PosM m u 6 0) ≠ 0)
    (hzero : ∀ k : Fin 14, gauge14FM m u k = 0) :
    IsNewtonian7CC (gauge14PosM m u) m (gauge14LamM m u) := by
  let q := gauge14PosM m u
  let lam := gauge14LamM m u
  let r : Fin 7 → Fin 3 → ℝ := fun i d => m i * (force7M q m i d - lam * q i d)
  have hm_ne : ∀ i : Fin 7, m i ≠ 0 := fun i => (hm i).ne'
  have hr0x : r 0 0 = 0 := by dsimp [r, lam, gauge14LamM, q, gauge14PosM, vec3]; ring
  have hr1x : r 1 0 = 0 := by dsimp [r]; rw [show force7M q m 1 0 - lam * q 1 0 = gauge14FM m u 0 from rfl, hzero 0, mul_zero]
  have hr1y : r 1 1 = 0 := by dsimp [r]; rw [show force7M q m 1 1 - lam * q 1 1 = gauge14FM m u 1 from rfl, hzero 1, mul_zero]
  have hr2 : ∀ d : Fin 3, r 2 d = 0 := fun d => by
    fin_cases d
    · dsimp [r]; rw [show force7M q m 2 0 - lam * q 2 0 = gauge14FM m u 2 from rfl, hzero 2, mul_zero]
    · dsimp [r]; rw [show force7M q m 2 1 - lam * q 2 1 = gauge14FM m u 3 from rfl, hzero 3, mul_zero]
    · dsimp [r]; rw [show force7M q m 2 2 - lam * q 2 2 = gauge14FM m u 4 from rfl, hzero 4, mul_zero]
  have hr3 : ∀ d : Fin 3, r 3 d = 0 := fun d => by
    fin_cases d
    · dsimp [r]; rw [show force7M q m 3 0 - lam * q 3 0 = gauge14FM m u 5 from rfl, hzero 5, mul_zero]
    · dsimp [r]; rw [show force7M q m 3 1 - lam * q 3 1 = gauge14FM m u 6 from rfl, hzero 6, mul_zero]
    · dsimp [r]; rw [show force7M q m 3 2 - lam * q 3 2 = gauge14FM m u 7 from rfl, hzero 7, mul_zero]
  have hr4 : ∀ d : Fin 3, r 4 d = 0 := fun d => by
    fin_cases d
    · dsimp [r]; rw [show force7M q m 4 0 - lam * q 4 0 = gauge14FM m u 8 from rfl, hzero 8, mul_zero]
    · dsimp [r]; rw [show force7M q m 4 1 - lam * q 4 1 = gauge14FM m u 9 from rfl, hzero 9, mul_zero]
    · dsimp [r]; rw [show force7M q m 4 2 - lam * q 4 2 = gauge14FM m u 10 from rfl, hzero 10, mul_zero]
  have hr5 : ∀ d : Fin 3, r 5 d = 0 := fun d => by
    fin_cases d
    · dsimp [r]; rw [show force7M q m 5 0 - lam * q 5 0 = gauge14FM m u 11 from rfl, hzero 11, mul_zero]
    · dsimp [r]; rw [show force7M q m 5 1 - lam * q 5 1 = gauge14FM m u 12 from rfl, hzero 12, mul_zero]
    · dsimp [r]; rw [show force7M q m 5 2 - lam * q 5 2 = gauge14FM m u 13 from rfl, hzero 13, mul_zero]
  have hr_sum : ∀ d : Fin 3, ∑ i : Fin 7, r i d = 0 := by
    intro d
    have h1 : ∑ i : Fin 7, r i d = (∑ i : Fin 7, m i * force7M q m i d) - lam * (∑ i : Fin 7, m i * q i d) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
    rw [h1, sum_m_force7M_eq_zero, gauge14PosM_com_zero (hm_ne 6) u d]; ring
  have hr6_eq : ∀ d : Fin 3, r 6 d = -(r 0 d + r 1 d) := by
    intro d; have h := hr_sum d
    rw [Fin.sum_univ_seven, hr2 d, hr3 d, hr4 d, hr5 d] at h; linarith
  have htorq : ∀ a b : Fin 3, ∑ i : Fin 7, (q i a * r i b - q i b * r i a) = 0 := by
    intro a b
    have h1 : ∑ i : Fin 7, (q i a * r i b - q i b * r i a) =
        ∑ i : Fin 7, m i * (q i a * force7M q m i b - q i b * force7M q m i a) := by
      refine Finset.sum_congr rfl fun i _ => by dsimp only [r]; ring
    rw [h1]; exact sum_m_torque7M_eq_zero q m a b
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
  have hr0z : r 0 2 = 0 := by
    have hmul : ((1 - q 6 0) * (u 1 - q 6 1) + q 6 1 * (u 0 - q 6 0)) * r 0 2 = 0 := by
      linear_combination (u 1 - q 6 1) * ht02 - (u 0 - q 6 0) * ht12
    exact (mul_eq_zero.mp hmul).resolve_left hdet2
  have hr1z : r 1 2 = 0 := by
    have hmul : ((1 - q 6 0) * (u 1 - q 6 1) + q 6 1 * (u 0 - q 6 0)) * r 1 2 = 0 := by
      linear_combination q 6 1 * ht02 + (1 - q 6 0) * ht12
    exact (mul_eq_zero.mp hmul).resolve_left hdet2
  have hr_all : ∀ i : Fin 7, ∀ d : Fin 3, force7M q m i d = lam * q i d := by
    intro i d
    have hri : r i d = 0 := by
      fin_cases i
      · fin_cases d; exact hr0x; exact hr0y; exact hr0z
      · fin_cases d; exact hr1x; exact hr1y; exact hr1z
      · exact hr2 d
      · exact hr3 d
      · exact hr4 d
      · exact hr5 d
      · change r 6 d = 0; rw [hr6_eq d]
        fin_cases d
        · change -(r 0 0 + r 1 0) = 0; rw [hr0x, hr1x]; ring
        · change -(r 0 1 + r 1 1) = 0; rw [hr0y, hr1y]; ring
        · change -(r 0 2 + r 1 2) = 0; rw [hr0z, hr1z]; ring
    have hdiff : force7M q m i d - lam * q i d = 0 := (mul_eq_zero.mp hri).resolve_left (hm_ne i)
    linarith
  have hlam_pos : 0 < lam := by
    have hdot := sum_m_dot_force7M_pos hm hcf
    have hrew : ∑ i : Fin 7, ∑ d : Fin 3, m i * (q i d * force7M q m i d) =
        lam * ∑ i : Fin 7, ∑ d : Fin 3, m i * (q i d) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hr_all i d]; ring
    rw [hrew] at hdot
    have hnorm_pos : 0 < ∑ i : Fin 7, ∑ d : Fin 3, m i * (q i d) ^ 2 := by
      have h0 : m 0 ≤ ∑ d : Fin 3, m 0 * (q 0 d) ^ 2 := by
        simp [Fin.sum_univ_three, hq0.1, hq0.2.1, hq0.2.2]
      have hle : (∑ d : Fin 3, m 0 * (q 0 d) ^ 2) ≤ ∑ i : Fin 7, ∑ d : Fin 3, m i * (q i d) ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ d : Fin 3, m i * (q i d) ^ 2)
          (fun i _ => Finset.sum_nonneg fun d _ => mul_nonneg (hm i).le (sq_nonneg _)) (Finset.mem_univ 0)
      linarith [hm 0]
    exact pos_of_mul_pos_left hdot hnorm_pos.le
  refine ⟨hlam_pos, hcf, fun i d => ?_⟩
  have hcm : (∑ k : Fin 7, m k * q k d) / (∑ k : Fin 7, m k) = 0 := by
    rw [gauge14PosM_com_zero (hm_ne 6) u d, zero_div]
  rw [hcm, sub_zero]
  exact hr_all i d

/-- Mass-weighted linear sensitivity `∂(gauge14PosM m u i d) / ∂(u k)`. -/
noncomputable def posCoeffM (m : Fin 7 → ℝ) (i : Fin 7) (d : Fin 3) (k : Fin 14) : ℝ :=
  if i = 0 then 0
  else if i = 6 then (if (gauge14Var k).2 = d then -m (gauge14Var k).1 / m 6 else 0)
  else if gauge14Var k = (i, d) then 1 else 0

noncomputable def posConstM (m : Fin 7 → ℝ) (i : Fin 7) (d : Fin 3) : ℝ :=
  if d = 0 then (if i = 0 then 1 else if i = 6 then -m 0 / m 6 else 0) else 0

lemma posCoeffM_one (i : Fin 7) (d : Fin 3) (k : Fin 14) :
    posCoeffM (fun _ => 1) i d k = (posCoeff i d k : ℝ) := by
  unfold posCoeffM posCoeff
  split_ifs <;> norm_num

lemma gauge14PosM_eq_affine (m : Fin 7 → ℝ) (u : Fin 14 → ℝ) (i : Fin 7) (d : Fin 3) :
    gauge14PosM m u i d = posConstM m i d + ∑ k : Fin 14, posCoeffM m i d k * u k := by
  fin_cases i <;> fin_cases d <;>
    simp [gauge14PosM, vec3, posConstM, posCoeffM, gauge14Var, Fin.sum_univ_succ] <;> ring

noncomputable def diffCoeffM (m : Fin 7 → ℝ) (i j : Fin 7) (d : Fin 3) (k : Fin 14) : ℝ :=
  posCoeffM m i d k - posCoeffM m j d k

lemma diffCoeffM_one (i j : Fin 7) (d : Fin 3) (k : Fin 14) :
    diffCoeffM (fun _ => 1) i j d k = (diffCoeff i j d k : ℝ) := by
  unfold diffCoeffM diffCoeff; rw [posCoeffM_one, posCoeffM_one]; push_cast; rfl

noncomputable def dForce7M (q : Fin 7 → Fin 3 → ℝ) (m : Fin 7 → ℝ) (i : Fin 7) (d : Fin 3) (k : Fin 14) : ℝ :=
  ∑ j : Fin 7, if j = i then 0 else
    m j * ((diffCoeffM m i j d k) * invCube (distSq (q i) (q j))
    + (q i d - q j d) * dInvCube (distSq (q i) (q j)) *
        (2 * ∑ c : Fin 3, (q i c - q j c) * diffCoeffM m i j c k))

noncomputable def gauge14JacM (m : Fin 7 → ℝ) (u : Fin 14 → ℝ) (r k : Fin 14) : ℝ :=
  let q := gauge14PosM m u
  let bd := gauge14Var r
  dForce7M q m bd.1 bd.2 k - dForce7M q m 0 0 k * q bd.1 bd.2 - gauge14LamM m u * posCoeffM m bd.1 bd.2 k

lemma dForce7M_one (q : Fin 7 → Fin 3 → ℝ) (i : Fin 7) (d : Fin 3) (k : Fin 14) :
    dForce7M q (fun _ => 1) i d k = dForce7 q i d k := by
  unfold dForce7M dForce7
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h]
  · simp only [h, ↓reduceIte, one_mul, diffCoeffM_one]

lemma gauge14JacM_one (u : Fin 14 → ℝ) (r k : Fin 14) :
    gauge14JacM (fun _ => 1) u r k = gauge14Jac u r k := by
  unfold gauge14JacM gauge14Jac; dsimp only
  have hpos : gauge14PosM (fun _ => 1) u = gauge14Pos u := by
    ext i d; exact gauge14PosM_one u i d
  rw [hpos, dForce7M_one, dForce7M_one, gauge14LamM_one, posCoeffM_one]

lemma hasDerivAt_gauge14PosM_seg (m : Fin 7 → ℝ) (x y : Fin 14 → ℝ) (t : ℝ) (i : Fin 7) (d : Fin 3) :
    HasDerivAt (fun s => gauge14PosM m (fun l => x l + s * (y l - x l)) i d)
      (∑ k : Fin 14, posCoeffM m i d k * (y k - x k)) t := by
  have hfun : (fun s => gauge14PosM m (fun l => x l + s * (y l - x l)) i d) =
      fun s => posConstM m i d + ∑ k : Fin 14, posCoeffM m i d k * (x k + s * (y k - x k)) := by
    ext s; exact gauge14PosM_eq_affine m _ i d
  rw [hfun]
  have hsum : HasDerivAt (fun s => ∑ k : Fin 14, posCoeffM m i d k * (x k + s * (y k - x k)))
      (∑ k : Fin 14, posCoeffM m i d k * (y k - x k)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hl : HasDerivAt (fun s : ℝ => x k + s * (y k - x k)) (y k - x k) t := by
      simpa using ((hasDerivAt_id t).mul_const (y k - x k)).const_add (x k)
    exact hl.const_mul (posCoeffM m i d k)
  exact hsum.const_add (posConstM m i d)

lemma hasDerivAt_gauge14DiffM_seg (m : Fin 7 → ℝ) (x y : Fin 14 → ℝ) (t : ℝ) (i j : Fin 7) (d : Fin 3) :
    HasDerivAt (fun s => gauge14PosM m (fun l => x l + s * (y l - x l)) i d -
                         gauge14PosM m (fun l => x l + s * (y l - x l)) j d)
      (∑ k : Fin 14, diffCoeffM m i j d k * (y k - x k)) t := by
  have hsub := (hasDerivAt_gauge14PosM_seg m x y t i d).sub (hasDerivAt_gauge14PosM_seg m x y t j d)
  refine hsub.congr_deriv ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by unfold diffCoeffM; ring

lemma hasDerivAt_gauge14DistSqM_seg (m : Fin 7 → ℝ) (x y : Fin 14 → ℝ) (t : ℝ) (i j : Fin 7) :
    let u := fun l => x l + t * (y l - x l)
    let q := gauge14PosM m u
    HasDerivAt (fun s => distSq (gauge14PosM m (fun l => x l + s * (y l - x l)) i)
                                (gauge14PosM m (fun l => x l + s * (y l - x l)) j))
      (∑ k : Fin 14, (2 * ∑ c : Fin 3, (q i c - q j c) * diffCoeffM m i j c k) * (y k - x k)) t := by
  intro u q; unfold distSq
  have hsum : HasDerivAt (fun s => ∑ c : Fin 3,
      (gauge14PosM m (fun l => x l + s * (y l - x l)) i c -
       gauge14PosM m (fun l => x l + s * (y l - x l)) j c) ^ 2)
      (∑ c : Fin 3, 2 * (q i c - q j c) * ∑ k : Fin 14, diffCoeffM m i j c k * (y k - x k)) t := by
    refine HasDerivAt.fun_sum fun c _ => ?_
    have hd := (hasDerivAt_gauge14DiffM_seg m x y t i j c).pow 2
    refine hd.congr_deriv ?_; dsimp only [q, u]; ring
  refine hsum.congr_deriv ?_
  have hrew : ∀ c : Fin 3, 2 * (q i c - q j c) * (∑ k : Fin 14, diffCoeffM m i j c k * (y k - x k)) =
      ∑ k : Fin 14, (2 * ((q i c - q j c) * diffCoeffM m i j c k)) * (y k - x k) := by
    intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hrew]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, Finset.sum_mul]

lemma hasDerivAt_force7M_seg (m : Fin 7 → ℝ) (x y : Fin 14 → ℝ) (t : ℝ)
    (hcf : ∀ i j : Fin 7, i ≠ j →
      0 < distSq (gauge14PosM m (fun l => x l + t * (y l - x l)) i)
                 (gauge14PosM m (fun l => x l + t * (y l - x l)) j))
    (i : Fin 7) (d : Fin 3) :
    HasDerivAt (fun s => force7M (gauge14PosM m (fun l => x l + s * (y l - x l))) m i d)
      (∑ k : Fin 14, dForce7M (gauge14PosM m (fun l => x l + t * (y l - x l))) m i d k * (y k - x k)) t := by
  let u := fun l => x l + t * (y l - x l)
  let q := gauge14PosM m u
  unfold force7M
  have hsum : HasDerivAt (fun s => ∑ j : Fin 7, if j = i then (0 : ℝ) else
      m j * (gauge14PosM m (fun l => x l + s * (y l - x l)) i d -
             gauge14PosM m (fun l => x l + s * (y l - x l)) j d) *
      invCube (distSq (gauge14PosM m (fun l => x l + s * (y l - x l)) i)
                      (gauge14PosM m (fun l => x l + s * (y l - x l)) j)))
      (∑ j : Fin 7, if j = i then (0 : ℝ) else
        (m j * ∑ k : Fin 14, diffCoeffM m i j d k * (y k - x k)) * invCube (distSq (q i) (q j)) +
        (m j * (q i d - q j d)) * (dInvCube (distSq (q i) (q j)) *
          ∑ k : Fin 14, (2 * ∑ c : Fin 3, (q i c - q j c) * diffCoeffM m i j c k) * (y k - x k))) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; exact hasDerivAt_const t (0 : ℝ)
    · simp only [hji, ↓reduceIte]
      have hdiff := (hasDerivAt_gauge14DiffM_seg m x y t i j d).const_mul (m j)
      have hr2 := hasDerivAt_gauge14DistSqM_seg m x y t i j
      have hic : HasDerivAt (fun s => invCube (distSq (gauge14PosM m (fun l => x l + s * (y l - x l)) i)
                                                      (gauge14PosM m (fun l => x l + s * (y l - x l)) j)))
          (dInvCube (distSq (q i) (q j)) *
            ∑ k : Fin 14, (2 * ∑ c : Fin 3, (q i c - q j c) * diffCoeffM m i j c k) * (y k - x k)) t :=
        HasDerivAt.comp t (hasDerivAt_invCube_alt (hcf i j (Ne.symm hji))) hr2
      exact hdiff.mul hic
  refine hsum.congr_deriv ?_
  unfold dForce7M
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [q, u]; ring

theorem gauge14M_hasDerivAt_seg (m : Fin 7 → ℝ) (x y : Fin 14 → ℝ) (t : ℝ)
    (hcf : ∀ i j : Fin 7, i ≠ j →
      0 < distSq (gauge14PosM m (fun l => x l + t * (y l - x l)) i)
                 (gauge14PosM m (fun l => x l + t * (y l - x l)) j))
    (r : Fin 14) :
    HasDerivAt (fun s => gauge14FM m (fun l => x l + s * (y l - x l)) r)
      (∑ k : Fin 14, gauge14JacM m (fun l => x l + t * (y l - x l)) r k * (y k - x k)) t := by
  let u := fun l => x l + t * (y l - x l)
  let bd := gauge14Var r
  have hf := hasDerivAt_force7M_seg m x y t hcf bd.1 bd.2
  have hlam := hasDerivAt_force7M_seg m x y t hcf 0 0
  have hpos := hasDerivAt_gauge14PosM_seg m x y t bd.1 bd.2
  have htot := hf.sub (hlam.mul hpos)
  refine htot.congr_deriv ?_
  unfold gauge14JacM gauge14LamM
  simp only [bd, u]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-! ## Section 3: Continuity & Formal Mass-Perturbation Continuation Theorem -/

private lemma continuousAt_finset_sum' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert b t hbt ih =>
    have hrew : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hbt
    rw [hrew]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_posCoeffM_at (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (i : Fin 7) (d : Fin 3) (k : Fin 14) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => posCoeffM p.1 i d k) (m0, u0) := by
  unfold posCoeffM
  split_ifs
  · exact continuousAt_const
  · exact ((continuous_apply (gauge14Var k).1).comp continuous_fst).continuousAt.neg.div
      (((continuous_apply (6 : Fin 7)).comp continuous_fst).continuousAt) hm6
  · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const

private lemma continuousAt_diffCoeffM (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (i j : Fin 7) (d : Fin 3) (k : Fin 14) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => diffCoeffM p.1 i j d k) (m0, u0) :=
  (continuousAt_posCoeffM_at m0 u0 hm6 i d k).sub (continuousAt_posCoeffM_at m0 u0 hm6 j d k)

private lemma continuousAt_gauge14PosM (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (i : Fin 7) (d : Fin 3) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => gauge14PosM p.1 p.2 i d) (m0, u0) := by
  have hrew : (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => gauge14PosM p.1 p.2 i d) =
      fun p => posConstM p.1 i d + ∑ k : Fin 14, posCoeffM p.1 i d k * p.2 k := by
    ext p; exact gauge14PosM_eq_affine p.1 p.2 i d
  rw [hrew]
  have hc : ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => posConstM p.1 i d) (m0, u0) := by
    unfold posConstM
    split_ifs
    · exact continuousAt_const
    · exact ((continuous_apply (0 : Fin 7)).comp continuous_fst).continuousAt.neg.div
        (((continuous_apply (6 : Fin 7)).comp continuous_fst).continuousAt) hm6
    · exact continuousAt_const
    · exact continuousAt_const
  refine hc.add (continuousAt_finset_sum' _ fun k _ => ?_)
  exact (continuousAt_posCoeffM_at m0 u0 hm6 i d k).mul
    ((continuous_apply k).comp continuous_snd).continuousAt

private lemma continuousAt_distSq_gauge14PosM (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (i j : Fin 7) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => distSq (gauge14PosM p.1 p.2 i) (gauge14PosM p.1 p.2 j)) (m0, u0) := by
  unfold distSq
  exact continuousAt_finset_sum' _ fun d _ =>
    ((continuousAt_gauge14PosM m0 u0 hm6 i d).sub (continuousAt_gauge14PosM m0 u0 hm6 j d)).pow 2

private lemma continuousAt_invCube_distSq (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (i j : Fin 7) (hpos : 0 < distSq (gauge14PosM m0 u0 i) (gauge14PosM m0 u0 j)) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) =>
      invCube (distSq (gauge14PosM p.1 p.2 i) (gauge14PosM p.1 p.2 j))) (m0, u0) := by
  unfold invCube
  exact (continuousAt_distSq_gauge14PosM m0 u0 hm6 i j).rpow_const (Or.inl hpos.ne')

private lemma continuousAt_dInvCube_distSq (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (i j : Fin 7) (hpos : 0 < distSq (gauge14PosM m0 u0 i) (gauge14PosM m0 u0 j)) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) =>
      dInvCube (distSq (gauge14PosM p.1 p.2 i) (gauge14PosM p.1 p.2 j))) (m0, u0) := by
  unfold dInvCube
  exact (continuousAt_const.mul (continuousAt_invCube_distSq m0 u0 hm6 i j hpos)).div
    (continuousAt_distSq_gauge14PosM m0 u0 hm6 i j) hpos.ne'

private lemma continuousAt_force7M (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14PosM m0 u0 i) (gauge14PosM m0 u0 j))
    (i : Fin 7) (d : Fin 3) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => force7M (gauge14PosM p.1 p.2) p.1 i d) (m0, u0) := by
  unfold force7M
  refine continuousAt_finset_sum' _ fun j _ => ?_
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; exact continuousAt_const
  · simp only [hji, ↓reduceIte]
    exact ((((continuous_apply j).comp continuous_fst).continuousAt).mul
      ((continuousAt_gauge14PosM m0 u0 hm6 i d).sub (continuousAt_gauge14PosM m0 u0 hm6 j d))).mul
      (continuousAt_invCube_distSq m0 u0 hm6 i j (hcf i j (Ne.symm hji)))

private lemma continuousAt_dForce7M (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14PosM m0 u0 i) (gauge14PosM m0 u0 j))
    (i : Fin 7) (d : Fin 3) (k : Fin 14) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => dForce7M (gauge14PosM p.1 p.2) p.1 i d k) (m0, u0) := by
  unfold dForce7M
  refine continuousAt_finset_sum' _ fun j _ => ?_
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; exact continuousAt_const
  · simp only [hji, ↓reduceIte]
    have ht1 := (continuousAt_diffCoeffM m0 u0 hm6 i j d k).mul
      (continuousAt_invCube_distSq m0 u0 hm6 i j (hcf i j (Ne.symm hji)))
    have hdr2 := (continuousAt_const : ContinuousAt (fun _ : (Fin 7 → ℝ) × (Fin 14 → ℝ) => (2 : ℝ)) (m0, u0)).mul
      (continuousAt_finset_sum' (Finset.univ : Finset (Fin 3)) fun c _ =>
        ((continuousAt_gauge14PosM m0 u0 hm6 i c).sub (continuousAt_gauge14PosM m0 u0 hm6 j c)).mul
          (continuousAt_diffCoeffM m0 u0 hm6 i j c k))
    have ht2 := (((continuousAt_gauge14PosM m0 u0 hm6 i d).sub (continuousAt_gauge14PosM m0 u0 hm6 j d)).mul
      (continuousAt_dInvCube_distSq m0 u0 hm6 i j (hcf i j (Ne.symm hji)))).mul hdr2
    exact (((continuous_apply j).comp continuous_fst).continuousAt).mul (ht1.add ht2)

private lemma continuousAt_gauge14FM (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14PosM m0 u0 i) (gauge14PosM m0 u0 j))
    (r : Fin 14) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => gauge14FM p.1 p.2 r) (m0, u0) := by
  unfold gauge14FM gauge14LamM
  exact (continuousAt_force7M m0 u0 hm6 hcf (gauge14Var r).1 (gauge14Var r).2).sub
    ((continuousAt_force7M m0 u0 hm6 hcf 0 0).mul
      (continuousAt_gauge14PosM m0 u0 hm6 (gauge14Var r).1 (gauge14Var r).2))

private lemma continuousAt_gauge14JacM (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14PosM m0 u0 i) (gauge14PosM m0 u0 j))
    (r k : Fin 14) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) => gauge14JacM p.1 p.2 r k) (m0, u0) := by
  unfold gauge14JacM gauge14LamM
  exact ((continuousAt_dForce7M m0 u0 hm6 hcf (gauge14Var r).1 (gauge14Var r).2 k).sub
    ((continuousAt_dForce7M m0 u0 hm6 hcf 0 0 k).mul
      (continuousAt_gauge14PosM m0 u0 hm6 (gauge14Var r).1 (gauge14Var r).2))).sub
    ((continuousAt_force7M m0 u0 hm6 hcf 0 0).mul
      (continuousAt_posCoeffM_at m0 u0 hm6 (gauge14Var r).1 (gauge14Var r).2 k))

private lemma continuousAt_tetDet6_gauge14PosM (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (a b c d : Fin 7) :
    ContinuousAt (fun p : (Fin 7 → ℝ) × (Fin 14 → ℝ) =>
      tetDet6 (gauge14PosM p.1 p.2 a) (gauge14PosM p.1 p.2 b)
              (gauge14PosM p.1 p.2 c) (gauge14PosM p.1 p.2 d)) (m0, u0) := by
  unfold tetDet6
  have h := fun i coord => continuousAt_gauge14PosM m0 u0 hm6 i coord
  exact ((((h b 0).sub (h a 0)).mul
      ((((h c 1).sub (h a 1)).mul ((h d 2).sub (h a 2))).sub
       (((h c 2).sub (h a 2)).mul ((h d 1).sub (h a 1))))).sub
    (((h b 1).sub (h a 1)).mul
      ((((h c 0).sub (h a 0)).mul ((h d 2).sub (h a 2))).sub
       (((h c 2).sub (h a 2)).mul ((h d 0).sub (h a 0)))))).add
    (((h b 2).sub (h a 2)).mul
      ((((h c 0).sub (h a 0)).mul ((h d 1).sub (h a 1))).sub
       (((h c 1).sub (h a 1)).mul ((h d 0).sub (h a 0)))))

private lemma list_all_finRange' {n : ℕ} {P : Fin n → Bool}
    (h : (List.finRange n).all P = true) (i : Fin n) : P i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private noncomputable def contrRow (A : Fin 14 → Fin 14 → ℚ) (i : Fin 14) (u : Fin 14 → ℝ) : ℝ :=
  ∑ j : Fin 14, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, (A i k : ℝ) * gauge14Jac u k j|

private noncomputable def contrRowM (A : Fin 14 → Fin 14 → ℚ) (i : Fin 14)
    (z : (Fin 7 → ℝ) × (Fin 14 → ℝ)) : ℝ :=
  ∑ j : Fin 14, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, (A i k : ℝ) * gauge14JacM z.1 z.2 k j|

private lemma contrRowM_one (A : Fin 14 → Fin 14 → ℚ) (i : Fin 14) (u : Fin 14 → ℝ) :
    contrRowM A i (fun _ => 1, u) = contrRow A i u := by
  unfold contrRowM contrRow
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : ∑ k : Fin 14, (A i k : ℝ) * gauge14JacM (fun _ => 1) u k j =
      ∑ k : Fin 14, (A i k : ℝ) * gauge14Jac u k j :=
    Finset.sum_congr rfl fun k _ => by rw [gauge14JacM_one]
  rw [hinner]

private lemma contrRow_eq (A : Fin 14 → Fin 14 → ℚ) (i : Fin 14) (u : Fin 14 → ℝ) :
    contrRow A i u = ∑ j : Fin 14, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, (A i k : ℝ) * gauge14Jac u k j| :=
  rfl

private lemma contrRowM_eq (A : Fin 14 → Fin 14 → ℚ) (i : Fin 14) (z : (Fin 7 → ℝ) × (Fin 14 → ℝ)) :
    contrRowM A i z = ∑ j : Fin 14, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, (A i k : ℝ) * gauge14JacM z.1 z.2 k j| :=
  rfl

attribute [irreducible] contrRow contrRowM

/-- Extract box contraction, inverse certificate, anchor nondegeneracy, and `tetDet6` nonvanishing
directly from `C.valid = true` at any `u ∈ closedBox C.x0 C.δ`. -/
private lemma gauge14Cert_box_props (C : Gauge14Cert) (hval : C.valid = true)
    {u : Fin 14 → ℝ} (hu : u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ)) :
    (∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14Pos u i) (gauge14Pos u j)) ∧
    (1 - gauge14Pos u 6 0 ≠ 0) ∧
    ((1 - gauge14Pos u 6 0) * (u 1 - gauge14Pos u 6 1) +
      gauge14Pos u 6 1 * (u 0 - gauge14Pos u 6 0) ≠ 0) ∧
    (tetDet6 (gauge14Pos u C.tetIdx.1) (gauge14Pos u C.tetIdx.2.1)
      (gauge14Pos u C.tetIdx.2.2.1) (gauge14Pos u C.tetIdx.2.2.2) ≠ 0) ∧
    (∀ i : Fin 14, contrRow C.A i u ≤ 1 / 2) ∧
    (∀ i : Fin 14, ∑ j : Fin 14,
      |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, (C.B0 i k : ℝ) * (C.A k j : ℝ)| ≤ 1 / 2) := by
  unfold Gauge14Cert.valid at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hB_chk⟩, hax_b⟩, hdet2_b⟩, htet_b⟩, _⟩, hJB_sub⟩, _⟩, _⟩, hcontr_b⟩, hinv_b⟩
  let qBI := gauge14PosIvl C.boxIvl
  let rBI := dist21Ivls qBI
  let dicB : Fin 21 → QIvl := fun p => QIvl.dInvCubeOf (rBI p) (C.icB p)
  let lamBI := force7Ivl qBI C.icB 0 0
  let dLamBI : Fin 14 → QIvl := fun k => dForce7Ivl qBI C.icB dicB 0 0 k
  have hbox_mem : ∀ k : Fin 14, (C.boxIvl k).Mem (u k) := fun k => by
    have hk := abs_le.mp (hu k)
    simp only [Gauge14Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hq := fun a d => gauge14PosIvl_sound hbox_mem a d
  have hp_all : ∀ p : Fin 21,
      0 < (rBI p).lo ∧ 0 < (C.icB p).lo ∧ 0 < (C.icB p).hi ∧
      (C.icB p).lo ^ 2 * (rBI p).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.icB p).hi ^ 2 * (rBI p).lo ^ 3 := by
    intro p
    have h := list_all_finRange' hB_chk p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14Pos u i) (gauge14Pos u j) := by
    intro i j hij
    have hne : pair21Idx i j ≠ none := fun h => hij ((pair21Idx_none_iff i j).mp h)
    cases hidx : pair21Idx i j with
    | none => exact absurd hidx hne
    | some p =>
      rw [pair21Idx_some_distSq (gauge14Pos u) i j p hidx]
      have hmem : (rBI p).Mem (distSq (gauge14Pos u (pair21 p).1) (gauge14Pos u (pair21 p).2)) :=
        distSqIvl_sound hq (pair21 p).1 (pair21 p).2
      have hlo : (0 : ℝ) < ((rBI p).lo : ℝ) := by exact_mod_cast (hp_all p).1
      exact lt_of_lt_of_le hlo hmem.1
  have hicB : ∀ p : Fin 21, (C.icB p).Mem (invCube (distSq (gauge14Pos u (pair21 p).1) (gauge14Pos u (pair21 p).2))) := by
    intro p; have ⟨h1, h2, h3, h4, h5⟩ := hp_all p
    exact QIvl.mem_invCube (distSqIvl_sound hq (pair21 p).1 (pair21 p).2) h1 h2 h3 h4 h5
  have hdicB : ∀ p : Fin 21, (dicB p).Mem (dInvCube (distSq (gauge14Pos u (pair21 p).1) (gauge14Pos u (pair21 p).2))) := by
    intro p; have ⟨h1, h2, _, _, _⟩ := hp_all p
    exact QIvl.mem_dInvCube (distSqIvl_sound hq (pair21 p).1 (pair21 p).2) (hicB p) h1 h2
  have h1_mem : (QIvl.const 1).Mem (1 : ℝ) := by simpa using QIvl.mem_const 1
  have hax : 1 - gauge14Pos u 6 0 ≠ 0 :=
    QIvl.ne_zero_of_pos_or_neg (h1_mem.mem_sub (hq 6 0)) hax_b
  have hdet2 : (1 - gauge14Pos u 6 0) * (u 1 - gauge14Pos u 6 1) +
      gauge14Pos u 6 1 * (u 0 - gauge14Pos u 6 0) ≠ 0 := by
    have hmem := ((h1_mem.mem_sub (hq 6 0)).mem_mul ((hbox_mem 1).mem_sub (hq 6 1))).mem_add
      ((hq 6 1).mem_mul ((hbox_mem 0).mem_sub (hq 6 0)))
    exact QIvl.ne_zero_of_pos_or_neg hmem hdet2_b
  have htet : tetDet6 (gauge14Pos u C.tetIdx.1) (gauge14Pos u C.tetIdx.2.1)
      (gauge14Pos u C.tetIdx.2.2.1) (gauge14Pos u C.tetIdx.2.2.2) ≠ 0 :=
    QIvl.ne_zero_of_pos_or_neg
      (tetDet6Ivl_sound (hq C.tetIdx.1) (hq C.tetIdx.2.1) (hq C.tetIdx.2.2.1) (hq C.tetIdx.2.2.2)) htet_b
  have hlamB := force7Ivl_sound hq hicB 0 0
  have hdLamB := fun k => dForce7Ivl_sound hq hicB hdicB 0 0 k
  have hJ_mem : ∀ r k : Fin 14, (C.JB r k).Mem (gauge14Jac u r k) := by
    intro r k
    have hraw : (gauge14JacIvl qBI C.icB dicB lamBI dLamBI r k).Mem (gauge14Jac u r k) := by
      unfold gauge14JacIvl gauge14Jac gauge14Lam
      have ht1 := dForce7Ivl_sound hq hicB hdicB (gauge14Var r).1 (gauge14Var r).2 k
      have ht2 := (hdLamB k).mem_mul (hq (gauge14Var r).1 (gauge14Var r).2)
      have ht3 : (if posCoeff (gauge14Var r).1 (gauge14Var r).2 k = 0 then QIvl.const 0
          else lamBI.scale (posCoeff (gauge14Var r).1 (gauge14Var r).2 k)).Mem
          (force7 (gauge14Pos u) 0 0 * (posCoeff (gauge14Var r).1 (gauge14Var r).2 k : ℝ)) := by
        split_ifs with h0
        · rw [h0]; exact (QIvl.mem_const 0).congr (by simp)
        · exact (hlamB.mem_scale (posCoeff (gauge14Var r).1 (gauge14Var r).2 k)).congr (by ring)
      exact (ht1.mem_sub ht2).mem_sub ht3
    exact hraw.of_subIvl (list_all_finRange' (list_all_finRange' hJB_sub r) k)
  have hcontr : ∀ i : Fin 14, contrRow C.A i u ≤ 1 / 2 := by
    intro i
    rw [contrRow_eq]
    have hleQ := of_decide_eq_true (list_all_finRange' hcontr_b i)
    have hleR : (∑ j : Fin 14, (((if i = j then QIvl.const 1 else QIvl.const 0).sub
        (QIvl.sumFin fun k => (C.JB k j).scale (C.A i k))).absMax : ℝ)) ≤ 1 / 2 := by
      have h0 : ((∑ j : Fin 14, ((if i = j then QIvl.const 1 else QIvl.const 0).sub
          (QIvl.sumFin fun k => (C.JB k j).scale (C.A i k))).absMax : ℚ) : ℝ) ≤ (1 / 2 : ℚ) := by
        exact_mod_cast hleQ
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h0
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hleR
    have h1 : (if i = j then QIvl.const 1 else QIvl.const 0).Mem (if i = j then (1 : ℝ) else 0) := by
      split_ifs
      · simpa using QIvl.mem_const 1
      · simpa using QIvl.mem_const 0
    have h2 : (QIvl.sumFin fun k => (C.JB k j).scale (C.A i k)).Mem
        (∑ k : Fin 14, (C.A i k : ℝ) * gauge14Jac u k j) :=
      QIvl.mem_sumFin fun k => (hJ_mem k j).mem_scale (C.A i k)
    exact QIvl.abs_le_absMax (h1.mem_sub h2)
  have hinv : ∀ i : Fin 14, ∑ j : Fin 14,
      |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, (C.B0 i k : ℝ) * (C.A k j : ℝ)| ≤ 1 / 2 := by
    intro i
    have hleQ := of_decide_eq_true (list_all_finRange' hinv_b i)
    have h0 : ((∑ j : Fin 14,
        |(if i = j then (1 : ℚ) else 0) - ∑ k : Fin 14, C.B0 i k * C.A k j| : ℚ) : ℝ) ≤ (1 / 2 : ℚ) := by
      exact_mod_cast hleQ
    simpa only [Rat.cast_sum, Rat.cast_abs, Rat.cast_sub, Rat.cast_mul,
      apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using h0
  exact ⟨hcf, hax, hdet2, htet, hcontr, hinv⟩

private lemma pair21_ne (p : Fin 21) : (pair21 p).1 ≠ (pair21 p).2 := by
  fin_cases p <;> decide

private lemma continuousAt_contrRowM (A : Fin 14 → Fin 14 → ℚ) (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ)
    (hm6 : m0 6 ≠ 0)
    (hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14PosM m0 u0 i) (gauge14PosM m0 u0 j))
    (i : Fin 14) :
    ContinuousAt (contrRowM A i) (m0, u0) := by
  have hfun : contrRowM A i = fun z =>
      ∑ j : Fin 14, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, (A i k : ℝ) * gauge14JacM z.1 z.2 k j| := by
    ext z; exact contrRowM_eq A i z
  rw [hfun]
  refine continuousAt_finset_sum' _ fun j _ => ?_
  exact (continuousAt_const.sub (continuousAt_finset_sum' _ fun k _ =>
    continuousAt_const.mul (continuousAt_gauge14JacM m0 u0 hm6 hcf k j))).abs

private lemma eventually_contrRowM (A : Fin 14 → Fin 14 → ℚ) (ustar : Fin 14 → ℝ)
    (hcf1 : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14PosM (fun _ => 1) ustar i) (gauge14PosM (fun _ => 1) ustar j))
    (hcontr0 : ∀ i : Fin 14, contrRow A i ustar ≤ 1 / 2) :
    ∀ᶠ z in nhds ((fun _ : Fin 7 => (1 : ℝ)), ustar), ∀ i : Fin 14, contrRowM A i z ≤ 3 / 4 := by
  rw [Filter.eventually_all]
  intro i
  have hlt : contrRowM A i (fun _ => 1, ustar) < 3 / 4 := by
    rw [contrRowM_one]
    have hstep : ∀ x : ℝ, x ≤ 1 / 2 → x < 3 / 4 := fun x hx => by linarith
    exact hstep _ (hcontr0 i)
  exact ((continuousAt_contrRowM A (fun _ => 1) ustar (by norm_num) hcf1 i).eventually (gt_mem_nhds hlt)).mono fun z hz => hz.le

/-- **Formal Mass-Perturbation Continuation Theorem (`continue_cert_near_equal_mass`):**
Every Lean-certified equal-mass configuration `C : Gauge14Cert` (`C.valid = true`) admits an
exact equal-mass root `u* ∈ closedBox C.x0 C.δ` that continues analytically to a strictly 3D,
14D-nondegenerate central configuration `u(m)` satisfying all 21 weighted Cartesian Newtonian
equations for every mass vector `m` sufficiently close to `(1, ..., 1)`, with `dist u(m) u* ≤ ε`
for arbitrarily small `ε > 0`. -/
theorem continue_cert_near_equal_mass (C : Gauge14Cert) (hval : C.valid = true) :
    ∃ ustar : Fin 14 → ℝ,
      ustar ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ) ∧
      ∀ ε > 0, ∃ η > 0, η ≤ 1 / 2 ∧
        ∀ m : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) →
          ∃ u : Fin 14 → ℝ,
            dist u ustar ≤ ε ∧
            IsNewtonian7CC (gauge14PosM m u) m (gauge14LamM m u) ∧
            Strictly3D7 (gauge14PosM m u) ∧
            (∀ v : Fin 14 → ℝ, (∀ r : Fin 14, ∑ k : Fin 14, gauge14JacM m u r k * v k = 0) → v = 0) := by
  rcases certify_gauge14_root C hval with ⟨ustar, hu_box, hu_cc, _, _⟩
  refine ⟨ustar, hu_box, fun ε hε => ?_⟩
  have ⟨hcf0, hax0, hdet20, htet0, hcontr0, hinv0⟩ := gauge14Cert_box_props C hval hu_box
  let m1 : Fin 7 → ℝ := fun _ => 1
  have hm1_6 : m1 6 ≠ 0 := by simp [m1]
  have hpos_eq : gauge14PosM m1 ustar = gauge14Pos ustar := by
    ext i d; exact gauge14PosM_one ustar i d
  have hcf1 : ∀ i j : Fin 7, i ≠ j → 0 < distSq (gauge14PosM m1 ustar i) (gauge14PosM m1 ustar j) := by
    rw [hpos_eq]; exact hcf0
  -- 1. Open neighborhood of `(m1, ustar)` where collision-freeness, gauge anchors, `tetDet6 ≠ 0`, and `3/4`-contraction hold
  have hcont_dist : ∀ p : Fin 21,
      ContinuousAt (fun z : (Fin 7 → ℝ) × (Fin 14 → ℝ) =>
        distSq (gauge14PosM z.1 z.2 (pair21 p).1) (gauge14PosM z.1 z.2 (pair21 p).2)) (m1, ustar) :=
    fun p => continuousAt_distSq_gauge14PosM m1 ustar hm1_6 (pair21 p).1 (pair21 p).2
  have hcont_ax : ContinuousAt (fun z : (Fin 7 → ℝ) × (Fin 14 → ℝ) => 1 - gauge14PosM z.1 z.2 6 0) (m1, ustar) :=
    continuousAt_const.sub (continuousAt_gauge14PosM m1 ustar hm1_6 6 0)
  have hcont_det2 : ContinuousAt (fun z : (Fin 7 → ℝ) × (Fin 14 → ℝ) =>
      (1 - gauge14PosM z.1 z.2 6 0) * (z.2 1 - gauge14PosM z.1 z.2 6 1) +
      gauge14PosM z.1 z.2 6 1 * (z.2 0 - gauge14PosM z.1 z.2 6 0)) (m1, ustar) :=
    ((continuousAt_const.sub (continuousAt_gauge14PosM m1 ustar hm1_6 6 0)).mul
      (((continuous_apply (1 : Fin 14)).comp continuous_snd).continuousAt.sub
        (continuousAt_gauge14PosM m1 ustar hm1_6 6 1))).add
      ((continuousAt_gauge14PosM m1 ustar hm1_6 6 1).mul
        (((continuous_apply (0 : Fin 14)).comp continuous_snd).continuousAt.sub
          (continuousAt_gauge14PosM m1 ustar hm1_6 6 0)))
  have hcont_tet : ContinuousAt (fun z : (Fin 7 → ℝ) × (Fin 14 → ℝ) =>
      tetDet6 (gauge14PosM z.1 z.2 C.tetIdx.1) (gauge14PosM z.1 z.2 C.tetIdx.2.1)
              (gauge14PosM z.1 z.2 C.tetIdx.2.2.1) (gauge14PosM z.1 z.2 C.tetIdx.2.2.2)) (m1, ustar) :=
    continuousAt_tetDet6_gauge14PosM m1 ustar hm1_6 C.tetIdx.1 C.tetIdx.2.1 C.tetIdx.2.2.1 C.tetIdx.2.2.2
  have hev_cf : ∀ᶠ z in nhds (m1, ustar), ∀ p : Fin 21,
      0 < distSq (gauge14PosM z.1 z.2 (pair21 p).1) (gauge14PosM z.1 z.2 (pair21 p).2) := by
    rw [Filter.eventually_all]
    intro p
    exact (hcont_dist p).eventually (lt_mem_nhds (hcf1 _ _ (pair21_ne p)))
  have hev_ax : ∀ᶠ z in nhds (m1, ustar), 1 - gauge14PosM z.1 z.2 6 0 ≠ 0 := by
    have h0 : 1 - gauge14PosM m1 ustar 6 0 ≠ 0 := by rw [hpos_eq]; exact hax0
    exact hcont_ax.eventually (isOpen_ne.mem_nhds h0)
  have hev_det2 : ∀ᶠ z in nhds (m1, ustar),
      (1 - gauge14PosM z.1 z.2 6 0) * (z.2 1 - gauge14PosM z.1 z.2 6 1) +
      gauge14PosM z.1 z.2 6 1 * (z.2 0 - gauge14PosM z.1 z.2 6 0) ≠ 0 := by
    have h0 : (1 - gauge14PosM m1 ustar 6 0) * (ustar 1 - gauge14PosM m1 ustar 6 1) +
        gauge14PosM m1 ustar 6 1 * (ustar 0 - gauge14PosM m1 ustar 6 0) ≠ 0 := by
      rw [hpos_eq]; exact hdet20
    exact hcont_det2.eventually (isOpen_ne.mem_nhds h0)
  have hev_tet : ∀ᶠ z in nhds (m1, ustar),
      tetDet6 (gauge14PosM z.1 z.2 C.tetIdx.1) (gauge14PosM z.1 z.2 C.tetIdx.2.1)
              (gauge14PosM z.1 z.2 C.tetIdx.2.2.1) (gauge14PosM z.1 z.2 C.tetIdx.2.2.2) ≠ 0 := by
    have h0 : tetDet6 (gauge14PosM m1 ustar C.tetIdx.1) (gauge14PosM m1 ustar C.tetIdx.2.1)
              (gauge14PosM m1 ustar C.tetIdx.2.2.1) (gauge14PosM m1 ustar C.tetIdx.2.2.2) ≠ 0 := by
      rw [hpos_eq]; exact htet0
    exact hcont_tet.eventually (isOpen_ne.mem_nhds h0)
  have hev_contr : ∀ᶠ z in nhds (m1, ustar), ∀ i : Fin 14, contrRowM C.A i z ≤ 3 / 4 :=
    eventually_contrRowM C.A ustar hcf1 hcontr0
  have hev_all := hev_cf.and (hev_ax.and (hev_det2.and (hev_tet.and hev_contr)))
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨R0, hR0_pos, hR0⟩
  -- Pick closed box radius `r = min (ε / 2) (R0 / 2) > 0` so `closedBox ustar r ⊂ ball ustar R0`
  let r : ℝ := min (ε / 2) (R0 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hR0_pos)
  have hr_le_eps : r ≤ ε := le_trans (min_le_left _ _) (by linarith)
  have hr_lt_R0 : r < R0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- 2. Open neighborhood of `m1` where `|∑ k, A i k * gauge14FM m ustar k| ≤ r / 4`
  have hF0_zero : ∀ k : Fin 14, gauge14FM m1 ustar k = 0 := by
    intro k
    rw [gauge14FM_one]
    have hcc_eq := hu_cc.2.2 (gauge14Var k).1 (gauge14Var k).2
    have hcm : (∑ j : Fin 7, (1 : ℝ) * gauge14Pos ustar j (gauge14Var k).2) / (∑ _j : Fin 7, (1 : ℝ)) = 0 := by
      simp only [one_mul, gauge14Pos_com_zero, zero_div]
    rw [hcm, sub_zero] at hcc_eq
    unfold gauge14F force7
    have hrew : (∑ j : Fin 7, if j = (gauge14Var k).1 then 0 else
        (gauge14Pos ustar (gauge14Var k).1 (gauge14Var k).2 - gauge14Pos ustar j (gauge14Var k).2) *
          invCube (distSq (gauge14Pos ustar (gauge14Var k).1) (gauge14Pos ustar j))) =
        gauge14Lam ustar * gauge14Pos ustar (gauge14Var k).1 (gauge14Var k).2 := by
      simpa only [one_mul] using hcc_eq
    linarith
  have hcont_AF : ∀ i : Fin 14, ContinuousAt (fun m : Fin 7 → ℝ => ∑ k : Fin 14, (C.A i k : ℝ) * gauge14FM m ustar k) m1 := by
    intro i
    refine continuousAt_finset_sum' _ fun k _ => continuousAt_const.mul ?_
    have h1 := continuousAt_gauge14FM m1 ustar hm1_6 hcf1 k
    have h2 : ContinuousAt (fun m : Fin 7 → ℝ => (m, ustar)) m1 :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ContinuousAt.comp (f := fun m : Fin 7 → ℝ => (m, ustar)) h1 h2
  have hev_AF : ∀ᶠ m in nhds m1, ∀ i : Fin 14, |∑ k : Fin 14, (C.A i k : ℝ) * gauge14FM m ustar k| ≤ r / 4 := by
    rw [Filter.eventually_all]
    intro i
    have hval0 : |∑ k : Fin 14, (C.A i k : ℝ) * gauge14FM m1 ustar k| < r / 4 := by
      simp [hF0_zero]; linarith
    exact ((hcont_AF i).abs.eventually (gt_mem_nhds hval0)).mono fun m hm => hm.le
  rw [Metric.eventually_nhds_iff] at hev_AF
  rcases hev_AF with ⟨R1, hR1_pos, hR1⟩
  let η : ℝ := min (1 / 2) (min R0 R1)
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min hR0_pos hR1_pos)
  refine ⟨η, hη_pos, min_le_left _ _, fun m hm_ball => ?_⟩
  have hm_dist : dist m m1 < η := by
    rw [dist_pi_lt_iff hη_pos]
    intro i; simpa [m1, Real.dist_eq] using hm_ball i
  have hm_lt_R0 : dist m m1 < R0 := lt_of_lt_of_le hm_dist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hm_lt_R1 : dist m m1 < R1 := lt_of_lt_of_le hm_dist (le_trans (min_le_right _ _) (min_le_right _ _))
  have hm_pos : ∀ i : Fin 7, 0 < m i := by
    intro i
    have h1 : |m i - 1| < 1 / 2 := lt_of_lt_of_le (hm_ball i) (min_le_left _ _)
    linarith [(abs_lt.mp h1).1]
  have hbox_R0 : ∀ u ∈ closedBox ustar r, dist (m, u) (m1, ustar) < R0 := by
    intro u hu
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hm_lt_R0, lt_of_le_of_lt (dist_pi_le_of_forall hr_pos.le hu) hr_lt_R0⟩
  have hcf_box : ∀ u ∈ closedBox ustar r, ∀ i j : Fin 7, i ≠ j →
      0 < distSq (gauge14PosM m u i) (gauge14PosM m u j) := by
    intro u hu i j hij
    have hne : pair21Idx i j ≠ none := fun h => hij ((pair21Idx_none_iff i j).mp h)
    cases hidx : pair21Idx i j with
    | none => exact absurd hidx hne
    | some p =>
      rw [pair21Idx_some_distSq (gauge14PosM m u) i j p hidx]
      exact (hR0 (hbox_R0 u hu)).1 p
  have hderiv : ∀ x ∈ closedBox ustar r, ∀ y ∈ closedBox ustar r, ∀ i : Fin 14, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => gauge14FM m (fun j => x j + s * (y j - x j)) i)
        (∑ j : Fin 14, gauge14JacM m (fun j => x j + t * (y j - x j)) i j * (y j - x j)) t := by
    intro x hx y hy i t ht
    exact gauge14M_hasDerivAt_seg m x y t (hcf_box _ (closedBox_convex_seg hx hy ht.1 ht.2)) i
  have hcenter : ∀ i : Fin 14, |∑ k : Fin 14, (C.A i k : ℝ) * gauge14FM m ustar k| ≤ r / 4 := hR1 hm_lt_R1
  have hcontr : ∀ u ∈ closedBox ustar r, ∀ i : Fin 14,
      ∑ j : Fin 14, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, (C.A i k : ℝ) * gauge14JacM m u k j| ≤ 3 / 4 :=
    fun u hu i => by rw [← contrRowM_eq C.A i (m, u)]; exact (hR0 (hbox_R0 u hu)).2.2.2.2 i
  rcases banach_krawczyk_fin_34 (gauge14FM m) (gauge14JacM m) ustar r hr_pos
      (fun i k => (C.A i k : ℝ)) (fun i k => (C.B0 i k : ℝ)) hderiv hcenter hcontr hinv0 with
    ⟨u, hu_box_r, hu_zero, hu_nondeg⟩
  have hprops := hR0 (hbox_R0 u hu_box_r)
  have hcc_m := gauge14_reconstruction_21eq_M m hm_pos u (hcf_box u hu_box_r)
    hprops.2.1 hprops.2.2.1 (fun k => congrFun hu_zero k)
  have h3d_m : Strictly3D7 (gauge14PosM m u) :=
    ⟨C.tetIdx.1, C.tetIdx.2.1, C.tetIdx.2.2.1, C.tetIdx.2.2.2, hprops.2.2.2.1⟩
  exact ⟨u, le_trans (dist_pi_le_of_forall hr_pos.le hu_box_r) hr_le_eps, hcc_m, h3d_m, hu_nondeg⟩

/-! ## Section 4: Fast Kernel-Certified Stabilizer Upper Bounds & Orbit Counting -/

/-- Exact normalized squared distance `2 * distSq (q i) (q j) / totalDistSq7 q`. -/
noncomputable def normDistPair (q : Fin 7 → Fin 3 → ℝ) (i j : Fin 7) : ℝ :=
  2 * distSq (q i) (q j) / totalDistSq7 q

lemma normDistPair_eq_of_labeledO3 {p q : Fin 7 → Fin 3 → ℝ}
    (h : AreLabeledSimilarO3 p q) (hq_pos : 0 < totalDistSq7 q) (i j : Fin 7) :
    normDistPair p i j = normDistPair q i j := by
  rcases h with ⟨s, hs, hd⟩
  have htot : totalDistSq7 p = s * totalDistSq7 q := by
    unfold totalDistSq7; simp_rw [hd, ← Finset.mul_sum]
  unfold normDistPair
  rw [hd i j, htot]
  have hs0 : s ≠ 0 := hs.ne'
  have hq0 : totalDistSq7 q ≠ 0 := hq_pos.ne'
  field_simp [hs0, hq0]

/-- Rational interval overlap test (`a ∩ b ≠ ∅`). -/
def ndOverlap (a b : QIvl) : Bool :=
  decide (a.lo ≤ b.hi) && decide (b.lo ≤ a.hi)

/-- Check if pair `(i, j)` and pair `(a, b)` have overlapping normalized distance intervals. -/
def pairCompat (ndB : Fin 21 → QIvl) (i j a b : Fin 7) : Bool :=
  match pair21Idx i j, pair21Idx a b with
  | some p, some q => ndOverlap (ndB p) (ndB q)
  | none, none => true
  | _, _ => false

/-- Check if `v` can be appended at index `k` to partial injection `chosen` (`chosen[i]` is `σ(i)` for `i < k`). -/
def canExtend (ndB : Fin 21 → QIvl) (chosen : List (Fin 7)) (k : Fin 7) (v : Fin 7) : Bool :=
  !(chosen.contains v) &&
    (chosen.zipIdx).all (fun (ci, idx) =>
      if h : idx < 7 then pairCompat ndB ⟨idx, h⟩ k ci v else true)

/-- Fast DFS backtracking enumerator of all permutations `σ ∈ S_7` compatible with `ndB`. -/
def dfsCompat (ndB : Fin 21 → QIvl) : (step : ℕ) → List (Fin 7) → List (List (Fin 7))
  | 0, chosen => [chosen]
  | step + 1, chosen =>
    let kNat := 6 - step
    if hk : kNat < 7 then
      let k : Fin 7 := ⟨kNat, hk⟩
      (List.finRange 7).flatMap fun v =>
        if canExtend ndB chosen k v then
          dfsCompat ndB step (chosen ++ [v])
        else []
    else []

def compatPermsList (ndB : Fin 21 → QIvl) : List (List (Fin 7)) :=
  dfsCompat ndB 7 []

/-- Check if an interval `I` has definite sign matching `baseI` (same strict sign, or ambiguous). -/
def tetSignCompat (baseI dI : QIvl) : Bool :=
  if decide (0 < baseI.lo) then decide (0 ≤ dI.hi)
  else if decide (baseI.hi < 0) then decide (dI.lo ≤ 0)
  else true

def getAt7 (L : List (Fin 7)) (i : Fin 7) : Fin 7 :=
  L.getD i.val 0

/-- Filter `compatPermsList C.ndB` to orientation-preserving (`SO(3)`) compatible permutations. -/
def compatPermsSO3List (C : Gauge14Cert) : List (List (Fin 7)) :=
  let qBI := gauge14PosIvl C.boxIvl
  let baseI := tetDet6Ivl (qBI C.tetIdx.1) (qBI C.tetIdx.2.1) (qBI C.tetIdx.2.2.1) (qBI C.tetIdx.2.2.2)
  (compatPermsList C.ndB).filter fun L =>
    let dI := tetDet6Ivl (qBI (getAt7 L C.tetIdx.1)) (qBI (getAt7 L C.tetIdx.2.1))
                         (qBI (getAt7 L C.tetIdx.2.2.1)) (qBI (getAt7 L C.tetIdx.2.2.2))
    tetSignCompat baseI dI

/-- Expected `O(3)` symmetry group orders `|G_k|` of `P01..P20`. -/
def symOrderO3 : Fin 20 → ℕ :=
  ![20, 4, 6, 4, 6, 8, 48, 12, 2, 6, 10, 12, 10, 2, 4, 12, 4, 2, 6, 4]

/-- Expected `SO(3)` symmetry group orders `|G_k ∩ SO(3)| = |G_k| / 2` of `P01..P20`. -/
def symOrderSO3 : Fin 20 → ℕ :=
  ![10, 2, 3, 2, 3, 4, 24, 6, 1, 3, 5, 6, 5, 1, 2, 6, 2, 1, 3, 2]

theorem sum_orbit_O3 : ∑ k : Fin 20, 5040 / symOrderO3 k = 20475 := by decide

theorem sum_orbit_SO3 : ∑ k : Fin 20, 5040 / symOrderSO3 k = 40950 := by decide

/-- Kernel-verified `O(3)` stabilizer upper bounds for all 20 polyhedra (6,724 total checks). -/
theorem all20_stab_O3_bounds :
    (List.finRange 20).all (fun k =>
      decide ((compatPermsList (all20Certs k).ndB).length ≤ symOrderO3 k)) = true := by
  decide +kernel

/-- Kernel-verified `SO(3)` stabilizer upper bounds for all 20 polyhedra (176 `tetDet6` checks). -/
theorem all20_stab_SO3_bounds :
    (List.finRange 20).all (fun k =>
      decide ((compatPermsSO3List (all20Certs k)).length ≤ symOrderSO3 k)) = true := by
  decide +kernel

private def permPrefix (σ : Equiv.Perm (Fin 7)) : (m : ℕ) → List (Fin 7)
  | 0 => []
  | m + 1 => if h : m < 7 then permPrefix σ m ++ [σ ⟨m, h⟩] else permPrefix σ m

private lemma permPrefix_length (σ : Equiv.Perm (Fin 7)) (m : ℕ) (hm : m ≤ 7) :
    (permPrefix σ m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : m < 7 := by omega
    simp [permPrefix, hlt, ih (by omega)]

private lemma permPrefix_getElem (σ : Equiv.Perm (Fin 7)) (m : ℕ) (hm : m ≤ 7) (i : ℕ) (hi : i < m) :
    (permPrefix σ m)[i]'(by rw [permPrefix_length σ m hm]; exact hi) = σ ⟨i, by omega⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hlt : m < 7 := by omega
    simp only [permPrefix, hlt, ↓reduceDIte]
    by_cases him : i < m
    · rw [List.getElem_append_left (by rw [permPrefix_length σ m (by omega)]; exact him)]
      exact ih (by omega) him
    · have hieq : i = m := by omega
      subst hieq
      rw [List.getElem_append_right (by rw [permPrefix_length σ i (by omega)])]
      simp [permPrefix_length σ i (by omega)]

private lemma mem_permPrefix_iff (σ : Equiv.Perm (Fin 7)) (m : ℕ) (hm : m ≤ 7) (v : Fin 7) :
    v ∈ permPrefix σ m ↔ ∃ i : Fin 7, i.val < m ∧ σ i = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨idx, hidx, hv⟩
    rw [permPrefix_length σ m hm] at hidx
    rw [permPrefix_getElem σ m hm idx hidx] at hv
    exact ⟨⟨idx, by omega⟩, hidx, hv⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i.val, by rw [permPrefix_length σ m hm]; exact hi, ?_⟩
    exact permPrefix_getElem σ m hm i.val hi

private lemma permPrefix_zipIdx_mem (σ : Equiv.Perm (Fin 7)) (m : ℕ) (hm : m ≤ 7)
    (ci : Fin 7) (idx : ℕ) (hmem : (ci, idx) ∈ (permPrefix σ m).zipIdx) :
    ∃ h7 : idx < 7, idx < m ∧ ci = σ ⟨idx, h7⟩ := by
  have hget : (permPrefix σ m)[idx]? = some ci := by
    simpa only [Nat.zero_add, Nat.sub_zero] using (List.mem_zipIdx_iff_getElem?.mp hmem)
  have hlen : idx < (permPrefix σ m).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    exact Option.some_ne_none ci hget.symm
  have hltm : idx < m := by rwa [permPrefix_length σ m hm] at hlen
  have h7 : idx < 7 := by omega
  rw [List.getElem?_eq_getElem hlen] at hget
  injection hget with hci
  rw [permPrefix_getElem σ m hm idx hltm] at hci
  exact ⟨h7, hltm, hci.symm⟩

private lemma dfsCompat_mem_of_perm (ndB : Fin 21 → QIvl) (σ : Equiv.Perm (Fin 7))
    (hcomp : ∀ a b : Fin 7, pairCompat ndB a b (σ a) (σ b) = true) :
    ∀ step : ℕ, step ≤ 7 → permPrefix σ 7 ∈ dfsCompat ndB step (permPrefix σ (7 - step)) := by
  intro step
  induction step with
  | zero => intro _; simp [dfsCompat]
  | succ step ih =>
    intro hle
    have hk : 6 - step < 7 := by omega
    have hsub : 7 - (step + 1) = 6 - step := by omega
    have hsub2 : 7 - step = (6 - step) + 1 := by omega
    simp only [dfsCompat, hk, ↓reduceDIte, List.mem_flatMap]
    refine ⟨σ ⟨6 - step, hk⟩, List.mem_finRange _, ?_⟩
    have hcan : canExtend ndB (permPrefix σ (7 - (step + 1))) ⟨6 - step, hk⟩ (σ ⟨6 - step, hk⟩) = true := by
      unfold canExtend
      rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
      constructor
      · by_contra hne
        have htrue : (permPrefix σ (7 - (step + 1))).contains (σ ⟨6 - step, hk⟩) = true :=
          Bool.eq_true_of_not_eq_false hne
        have hmem : σ ⟨6 - step, hk⟩ ∈ permPrefix σ (7 - (step + 1)) := List.contains_iff_mem.mp htrue
        rcases (mem_permPrefix_iff σ (7 - (step + 1)) (by omega) _).mp hmem with ⟨i, hi, heq⟩
        have := σ.injective heq
        have : i.val = 6 - step := congrArg Fin.val this
        omega
      · rintro ⟨ci, idx⟩ hmem
        have ⟨hidx7, _, hci⟩ := permPrefix_zipIdx_mem σ (7 - (step + 1)) (by omega) ci idx hmem
        simp only [hidx7, ↓reduceDIte, hci]
        exact hcomp ⟨idx, hidx7⟩ ⟨6 - step, hk⟩
    simp only [hcan, ↓reduceIte]
    have hpref : permPrefix σ (7 - (step + 1)) ++ [σ ⟨6 - step, hk⟩] = permPrefix σ (7 - step) := by
      rw [hsub, hsub2]; simp [permPrefix, hk]
    rw [hpref]
    exact ih (by omega)

lemma mem_compatPermsList_of_perm (ndB : Fin 21 → QIvl) (σ : Equiv.Perm (Fin 7))
    (hcomp : ∀ a b : Fin 7, pairCompat ndB a b (σ a) (σ b) = true) :
    permPrefix σ 7 ∈ compatPermsList ndB := by
  simpa [compatPermsList, permPrefix] using dfsCompat_mem_of_perm ndB σ hcomp 7 le_rfl

lemma permPrefix7_injective : Function.Injective (fun σ : Equiv.Perm (Fin 7) => permPrefix σ 7) := by
  intro σ1 σ2 heq
  ext i
  have h1 := permPrefix_getElem σ1 7 le_rfl i.val i.isLt
  have h2 := permPrefix_getElem σ2 7 le_rfl i.val i.isLt
  have hget : (permPrefix σ1 7)[i.val]'(by rw [permPrefix_length σ1 7 le_rfl]; exact i.isLt) =
      (permPrefix σ2 7)[i.val]'(by rw [permPrefix_length σ2 7 le_rfl]; exact i.isLt) := by
    congr 1
  rw [h1, h2] at hget
  exact congrArg Fin.val hget

lemma getAt7_permPrefix7 (σ : Equiv.Perm (Fin 7)) (i : Fin 7) :
    getAt7 (permPrefix σ 7) i = σ i := by
  unfold getAt7
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [permPrefix_length σ 7 le_rfl]; exact i.isLt)]
  simp only [Option.getD_some]
  exact permPrefix_getElem σ 7 le_rfl i.val i.isLt

/-- Cardinality of compatible `O(3)` permutations is bounded by `symOrderO3 k`. -/
lemma card_compat_O3_le (k : Fin 20) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter fun σ =>
      ∀ a b : Fin 7, pairCompat (all20Certs k).ndB a b (σ a) (σ b) = true).card ≤ symOrderO3 k := by
  have hlen : (compatPermsList (all20Certs k).ndB).length ≤ symOrderO3 k :=
    of_decide_eq_true (list_all_finRange' all20_stab_O3_bounds k)
  calc ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter fun σ =>
          ∀ a b : Fin 7, pairCompat (all20Certs k).ndB a b (σ a) (σ b) = true).card
      = (((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter fun σ =>
          ∀ a b : Fin 7, pairCompat (all20Certs k).ndB a b (σ a) (σ b) = true).image
          (fun σ => permPrefix σ 7)).card :=
        (Finset.card_image_of_injective _ permPrefix7_injective).symm
    _ ≤ (compatPermsList (all20Certs k).ndB).toFinset.card := by
        refine Finset.card_le_card fun L hL => ?_
        rcases Finset.mem_image.mp hL with ⟨σ, hσ, rfl⟩
        exact List.mem_toFinset.mpr (mem_compatPermsList_of_perm _ σ (Finset.mem_filter.mp hσ).2)
    _ ≤ (compatPermsList (all20Certs k).ndB).length := List.toFinset_card_le _
    _ ≤ symOrderO3 k := hlen

/-- Cardinality of compatible `SO(3)` permutations is bounded by `symOrderSO3 k`. -/
lemma card_compat_SO3_le (k : Fin 20) :
    let C := all20Certs k
    let qBI := gauge14PosIvl C.boxIvl
    let baseI := tetDet6Ivl (qBI C.tetIdx.1) (qBI C.tetIdx.2.1) (qBI C.tetIdx.2.2.1) (qBI C.tetIdx.2.2.2)
    ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter fun σ =>
      (∀ a b : Fin 7, pairCompat C.ndB a b (σ a) (σ b) = true) ∧
      tetSignCompat baseI
        (tetDet6Ivl (qBI (σ C.tetIdx.1)) (qBI (σ C.tetIdx.2.1))
                    (qBI (σ C.tetIdx.2.2.1)) (qBI (σ C.tetIdx.2.2.2))) = true).card ≤ symOrderSO3 k := by
  intro C qBI baseI
  have hlen : (compatPermsSO3List C).length ≤ symOrderSO3 k :=
    of_decide_eq_true (list_all_finRange' all20_stab_SO3_bounds k)
  calc ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter fun σ =>
          (∀ a b : Fin 7, pairCompat C.ndB a b (σ a) (σ b) = true) ∧
          tetSignCompat baseI
            (tetDet6Ivl (qBI (σ C.tetIdx.1)) (qBI (σ C.tetIdx.2.1))
                        (qBI (σ C.tetIdx.2.2.1)) (qBI (σ C.tetIdx.2.2.2))) = true).card
      = (((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter fun σ =>
          (∀ a b : Fin 7, pairCompat C.ndB a b (σ a) (σ b) = true) ∧
          tetSignCompat baseI
            (tetDet6Ivl (qBI (σ C.tetIdx.1)) (qBI (σ C.tetIdx.2.1))
                        (qBI (σ C.tetIdx.2.2.1)) (qBI (σ C.tetIdx.2.2.2))) = true).image
          (fun σ => permPrefix σ 7)).card :=
        (Finset.card_image_of_injective _ permPrefix7_injective).symm
    _ ≤ (compatPermsSO3List C).toFinset.card := by
        refine Finset.card_le_card fun L hL => ?_
        rcases Finset.mem_image.mp hL with ⟨σ, hσ, rfl⟩
        rcases (Finset.mem_filter.mp hσ).2 with ⟨hcomp, hsign⟩
        rw [List.mem_toFinset]
        unfold compatPermsSO3List
        rw [List.mem_filter]
        refine ⟨mem_compatPermsList_of_perm C.ndB σ hcomp, ?_⟩
        simpa [getAt7_permPrefix7] using hsign
    _ ≤ (compatPermsSO3List C).length := List.toFinset_card_le _
    _ ≤ symOrderSO3 k := hlen

/-- Greedy orbit-counting lemma: if every `x ∈ T` is related by a symmetric relation `R` to at
most `d` elements of `T`, then `T` contains an `R`-independent subset `S ⊆ T` with `T.card ≤ S.card * d`. -/
lemma exists_independent_subset_of_deg_le {α : Type*} [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (hrefl : ∀ x, R x x) (hsym : ∀ x y, R x y → R y x)
    (d : ℕ) (T : Finset α) (hdeg : ∀ x ∈ T, (T.filter (R x)).card ≤ d) :
    ∃ S : Finset α, S ⊆ T ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R x y) ∧ T.card ≤ S.card * d := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hT : T = ∅
    · subst hT; refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩; simp at hn; omega
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      let rem := T.filter (fun y => ¬ R x y)
      have hx_not_rem : x ∉ rem := by simp [rem, hrefl x]
      have hrem_sub : rem ⊆ T := Finset.filter_subset _ _
      have hrem_lt : rem.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hrem_sub, fun h => hx_not_rem (h ▸ hx)⟩)
      have hdeg_rem : ∀ y ∈ rem, (rem.filter (R y)).card ≤ d := fun y hy =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hrem_sub)) (hdeg y (hrem_sub hy))
      rcases ih rem.card hrem_lt rem hdeg_rem rfl with ⟨S, hS_sub, hS_ind, hS_card⟩
      refine ⟨insert x S, Finset.insert_subset hx (hS_sub.trans hrem_sub), ?_, ?_⟩
      · intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | haS
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · exact absurd rfl hne
          · exact (Finset.mem_filter.mp (hS_sub hbS)).2
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · intro hba; exact (Finset.mem_filter.mp (hS_sub haS)).2 (hsym _ _ hba)
          · exact hS_ind a haS b hbS hne
      · have hx_not_S : x ∉ S := fun h => hx_not_rem (hS_sub h)
        have hdisj : Disjoint (T.filter (R x)) rem :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : T.filter (R x) ∪ rem = T := by
          ext y; simp only [Finset.mem_union, Finset.mem_filter, rem]; tauto
        have hsplit : T.card = (T.filter (R x)).card + rem.card := by
          calc T.card = (T.filter (R x) ∪ rem).card := congrArg Finset.card hunion.symm
            _ = (T.filter (R x)).card + rem.card := Finset.card_union_of_disjoint hdisj
        rw [Finset.card_insert_of_notMem hx_not_S, Nat.succ_mul]
        have hd_x := hdeg x hx
        omega

/-! ## Section 5: Main Formal Perturbation Theorems (20 Unlabeled, 20,475 mod O(3), 40,950 mod SO(3)) -/

private lemma pair21Idx_card_none' :
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ij => pair21Idx ij.1 ij.2 = none).card = 7 := by
  decide

private lemma pair21Idx_card_some' (p : Fin 21) :
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ij => pair21Idx ij.1 ij.2 = some p).card = 2 := by
  fin_cases p <;> decide

private lemma totalDistSq7_eq_two_sum21' (q : Fin 7 → Fin 3 → ℝ) :
    totalDistSq7 q = 2 * ∑ p : Fin 21, distSq (q (pair21 p).1) (q (pair21 p).2) := by
  classical
  unfold totalDistSq7
  rw [← Fintype.sum_prod_type']
  have hpart : ∑ ij : Fin 7 × Fin 7, distSq (q ij.1) (q ij.2) =
      ∑ o : Option (Fin 21), ∑ ij ∈ Finset.univ.filter (fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = o),
        distSq (q ij.1) (q ij.2) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext ij; simp
    · intro o1 _ o2 _ hne; exact Finset.disjoint_left.mpr fun ij h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Fintype.sum_option]
  have h0 : ∑ ij ∈ Finset.univ.filter (fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = none),
      distSq (q ij.1) (q ij.2) = 0 := by
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [(pair21Idx_none_iff ij.1 ij.2).mp (Finset.mem_filter.mp hij).2, distSq_self]
  rw [h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∑ ij ∈ Finset.univ.filter (fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p),
      distSq (q ij.1) (q ij.2) =
      ∑ _ij ∈ Finset.univ.filter (fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p),
        distSq (q (pair21 p).1) (q (pair21 p).2) :=
    Finset.sum_congr rfl fun ij hij => pair21Idx_some_distSq q ij.1 ij.2 p (Finset.mem_filter.mp hij).2
  rw [hconst, Finset.sum_const, pair21Idx_card_some' p, nsmul_eq_mul]; norm_num

/-- Helper: extract normalized distance bounds `(C.ndB p).Mem (dR p / SR)` for `u ∈ closedBox C.x0 C.δ`. -/
private lemma gauge14Cert_ndB_mem (C : Gauge14Cert) (hval : C.valid = true)
    {u : Fin 14 → ℝ} (hu : u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ)) :
    0 < totalDistSq7 (gauge14Pos u) ∧
    ∀ p : Fin 21, (C.ndB p).Mem (normDistPair (gauge14Pos u) (pair21 p).1 (pair21 p).2) := by
  have ⟨hcf, _, _, _, _, _⟩ := gauge14Cert_box_props C hval hu
  unfold Gauge14Cert.valid at hval
  simp only [Bool.and_eq_true] at hval
  have hB_chk := hval.1.1.1.1.1.1.1.1.1.2
  have hnd_sub := hval.1.1.1.2
  let q := gauge14Pos u
  let qBI := gauge14PosIvl C.boxIvl
  let rBI := dist21Ivls qBI
  let SI := QIvl.sumFin rBI
  have hbox_mem : ∀ k : Fin 14, (C.boxIvl k).Mem (u k) := fun k => by
    have hk := abs_le.mp (hu k)
    simp only [Gauge14Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hq : ∀ i d, (qBI i d).Mem (q i d) := fun i d => gauge14PosIvl_sound hbox_mem i d
  let dR : Fin 21 → ℝ := fun p => distSq (q (pair21 p).1) (q (pair21 p).2)
  let SR : ℝ := ∑ p : Fin 21, dR p
  have hd_mem : ∀ p : Fin 21, (rBI p).Mem (dR p) := fun p => distSqIvl_sound hq (pair21 p).1 (pair21 p).2
  have hr_pos : ∀ p : Fin 21, (0 : ℝ) < ((rBI p).lo : ℝ) := fun p => by
    have h := list_all_finRange' hB_chk p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1.1.1
  have hd_pos : ∀ p : Fin 21, 0 < dR p := fun p => lt_of_lt_of_le (hr_pos p) (hd_mem p).1
  have hS_mem : SI.Mem SR := QIvl.mem_sumFin hd_mem
  have hSI_lo_pos : (0 : ℝ) < (SI.lo : ℝ) := by
    simp only [SI, QIvl.sumFin, Rat.cast_sum]
    exact Finset.sum_pos (fun p _ => hr_pos p) Finset.univ_nonempty
  have hSR_pos : 0 < SR := lt_of_lt_of_le hSI_lo_pos hS_mem.1
  have hSI_hi_pos : (0 : ℝ) < (SI.hi : ℝ) := lt_of_lt_of_le hSR_pos hS_mem.2
  have htot : totalDistSq7 q = 2 * SR := totalDistSq7_eq_two_sum21' q
  refine ⟨by rw [htot]; positivity, fun p => ?_⟩
  have hnd_eq : normDistPair q (pair21 p).1 (pair21 p).2 = dR p / SR := by
    unfold normDistPair; rw [htot]; have hS0 : SR ≠ 0 := hSR_pos.ne'; dsimp only [dR]; field_simp [hS0]
  rw [hnd_eq]
  have hraw : (normDistIvls7 qBI p).Mem (dR p / SR) := by
    dsimp only [normDistIvls7, QIvl.Mem]; simp only [Rat.cast_div]
    constructor
    · rw [div_le_div_iff₀ hSI_hi_pos hSR_pos]
      exact le_trans (mul_le_mul_of_nonneg_right (hd_mem p).1 hSR_pos.le)
        (mul_le_mul_of_nonneg_left hS_mem.2 (hd_pos p).le)
    · rw [div_le_div_iff₀ hSR_pos hSI_lo_pos]
      exact le_trans (mul_le_mul_of_nonneg_left hS_mem.1 (hd_pos p).le)
        (mul_le_mul_of_nonneg_right (hd_mem p).2 hSR_pos.le)
  exact hraw.of_subIvl (list_all_finRange' hnd_sub p)

private lemma continuousAt_totalDistSq7_gauge14PosM (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0) :
    ContinuousAt (fun z : (Fin 7 → ℝ) × (Fin 14 → ℝ) => totalDistSq7 (gauge14PosM z.1 z.2)) (m0, u0) := by
  unfold totalDistSq7
  exact continuousAt_finset_sum' _ fun i _ => continuousAt_finset_sum' _ fun j _ =>
    continuousAt_distSq_gauge14PosM m0 u0 hm6 i j

private lemma continuousAt_normDistPair_gauge14PosM (m0 : Fin 7 → ℝ) (u0 : Fin 14 → ℝ) (hm6 : m0 6 ≠ 0)
    (htot : 0 < totalDistSq7 (gauge14PosM m0 u0)) (i j : Fin 7) :
    ContinuousAt (fun z : (Fin 7 → ℝ) × (Fin 14 → ℝ) => normDistPair (gauge14PosM z.1 z.2) i j) (m0, u0) := by
  unfold normDistPair
  exact (continuousAt_const.mul (continuousAt_distSq_gauge14PosM m0 u0 hm6 i j)).div
    (continuousAt_totalDistSq7_gauge14PosM m0 u0 hm6) htot.ne'

/-- Abstract existence of a strictly shifted cut threshold `t' ∈ (0, t)` lying strictly between
all `nd.hi < t` and `t`. Packaging via `Classical.choose` keeps `cutShift` completely opaque! -/
private lemma exists_cutShiftGen (nd : Fin 20 → Fin 21 → QIvl) {tQ : ℚ} (ht : 0 < tQ) :
    ∃ t' : ℝ, 0 < t' ∧ t' < (tQ : ℝ) ∧
      (∀ (r : Fin 20) (p : Fin 21), (nd r p).hi < tQ → ((nd r p).hi : ℝ) < t') ∧
      (∀ (r : Fin 20) (p : Fin 21), tQ ≤ (nd r p).lo → t' < ((nd r p).lo : ℝ)) := by
  have htR : (0 : ℝ) < (tQ : ℝ) := by exact_mod_cast ht
  let f : Fin 20 × Fin 21 → ℝ := fun rp => if (nd rp.1 rp.2).hi < tQ then ((nd rp.1 rp.2).hi : ℝ) else 0
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin 20 × Fin 21)) f Finset.univ_nonempty with ⟨rp0, _, hrp0⟩
  have hfrp0_lt : f rp0 < (tQ : ℝ) := by
    dsimp only [f]
    split_ifs with h
    · exact_mod_cast h
    · exact htR
  let M : ℝ := max (0 : ℝ) (f rp0)
  have hM_lt : M < (tQ : ℝ) := max_lt htR hfrp0_lt
  have hM_nonneg : (0 : ℝ) ≤ M := le_max_left _ _
  refine ⟨(M + (tQ : ℝ)) / 2, by linarith, by linarith, ?_, ?_⟩
  · intro r p hlt
    have h1 : f (r, p) ≤ f rp0 := hrp0 (r, p) (Finset.mem_univ _)
    have hf_eq : f (r, p) = ((nd r p).hi : ℝ) := by dsimp only [f]; simp only [hlt, ↓reduceIte]
    have hle1 : ((nd r p).hi : ℝ) ≤ f rp0 := hf_eq ▸ h1
    have hle2 : ((nd r p).hi : ℝ) ≤ M := le_trans hle1 (le_max_right _ _)
    linarith
  · intro r p hge
    have hgeR : (tQ : ℝ) ≤ ((nd r p).lo : ℝ) := by exact_mod_cast hge
    linarith

private lemma exists_cutShift (i j : Fin 20) :
    ∃ t' : ℝ, 0 < cutWitness20 i j →
      0 < t' ∧ t' < (cutWitness20 i j : ℝ) ∧
      (∀ (r : Fin 20) (p : Fin 21), ((all20Certs r).ndB p).hi < cutWitness20 i j →
        (((all20Certs r).ndB p).hi : ℝ) < t') ∧
      (∀ (r : Fin 20) (p : Fin 21), cutWitness20 i j ≤ ((all20Certs r).ndB p).lo →
        t' < (((all20Certs r).ndB p).lo : ℝ)) := by
  by_cases ht : 0 < cutWitness20 i j
  · rcases exists_cutShiftGen (fun r => (all20Certs r).ndB) ht with ⟨t', h⟩
    exact ⟨t', fun _ => h⟩
  · exact ⟨0, fun h => absurd h ht⟩

private noncomputable def cutShift (i j : Fin 20) : ℝ :=
  Classical.choose (exists_cutShift i j)

private lemma cutShift_props {i j : Fin 20} (ht : 0 < cutWitness20 i j) :
    0 < cutShift i j ∧
    cutShift i j < (cutWitness20 i j : ℝ) ∧
    (∀ (r : Fin 20) (p : Fin 21), ((all20Certs r).ndB p).hi < cutWitness20 i j →
      (((all20Certs r).ndB p).hi : ℝ) < cutShift i j) ∧
    (∀ (r : Fin 20) (p : Fin 21), cutWitness20 i j ≤ ((all20Certs r).ndB p).lo →
      cutShift i j < (((all20Certs r).ndB p).lo : ℝ)) :=
  Classical.choose_spec (exists_cutShift i j) ht

private lemma card_lt_bounds_of_strict {q : Fin 7 → Fin 3 → ℝ} {ndB : Fin 21 → QIvl} {t : ℚ} {t' : ℝ}
    (ht' : 0 < t')
    (hlo_lt : ∀ p : Fin 21, (ndB p).hi < t → normDistPair q (pair21 p).1 (pair21 p).2 < t')
    (hhi_gt : ∀ p : Fin 21, t ≤ (ndB p).lo → t' < normDistPair q (pair21 p).1 (pair21 p).2) :
    7 + 2 * countMinLt7 ndB t ≤
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ij => normDistPair q ij.1 ij.2 < t').card ∧
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ij => normDistPair q ij.1 ij.2 < t').card ≤
      7 + 2 * countMaxLt7 ndB t := by
  classical
  let P : Fin 7 × Fin 7 → Prop := fun ij => normDistPair q ij.1 ij.2 < t'
  have hpart : (Finset.univ.filter P).card =
      ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = none).filter P).card +
      ∑ p : Fin 21, ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).filter P).card := by
    have h1 : (Finset.univ.filter P).card =
        ∑ o : Option (Fin 21), ((Finset.univ.filter P).filter fun ij => pair21Idx ij.1 ij.2 = o).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ij; simp
      · intro o1 _ o2 _ hne; exact Finset.disjoint_left.mpr fun ij h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1, Fintype.sum_option]
    have hnone_eq : ((Finset.univ.filter P).filter fun ij => pair21Idx ij.1 ij.2 = none) =
        ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = none).filter P) := by
      ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    have hsome_eq : ∀ p : Fin 21, ((Finset.univ.filter P).filter fun ij => pair21Idx ij.1 ij.2 = some p) =
        ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).filter P) := by
      intro p; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [hnone_eq]; simp_rw [hsome_eq]
  have hnone : ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = none).filter P).card = 7 := by
    rw [Finset.filter_true_of_mem, pair21Idx_card_none']
    intro ij hij
    have heq := (pair21Idx_none_iff ij.1 ij.2).mp (Finset.mem_filter.mp hij).2
    dsimp only [P, normDistPair]; rw [heq, distSq_self]; simpa using ht'
  have hsome_val : ∀ (p : Fin 21) (ij : Fin 7 × Fin 7), pair21Idx ij.1 ij.2 = some p →
      normDistPair q ij.1 ij.2 = normDistPair q (pair21 p).1 (pair21 p).2 := by
    intro p ij hcls; unfold normDistPair; rw [pair21Idx_some_distSq q ij.1 ij.2 p hcls]
  constructor
  · rw [hpart, hnone]
    have hle : 2 * countMinLt7 ndB t ≤
        ∑ p : Fin 21, ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).filter P).card := by
      unfold countMinLt7; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hlt
      · rw [Finset.filter_true_of_mem, pair21Idx_card_some']
        · norm_num
        · intro ij hij; dsimp only [P]; rw [hsome_val p ij (Finset.mem_filter.mp hij).2]; exact hlo_lt p hlt
      · simp
    omega
  · rw [hpart, hnone]
    have hge : ∑ p : Fin 21, ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).filter P).card ≤
        2 * countMaxLt7 ndB t := by
      unfold countMaxLt7; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hlt
      · calc ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).filter P).card
            ≤ (Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).card :=
              Finset.card_filter_le _ _
          _ = 2 * 1 := by rw [pair21Idx_card_some' p]
      · have hge_t : t ≤ (ndB p).lo := le_of_not_gt hlt
        rw [Finset.filter_false_of_mem]
        · simp
        · intro ij hij; dsimp only [P]; rw [hsome_val p ij (Finset.mem_filter.mp hij).2]
          exact not_lt.mpr (hhi_gt p hge_t).le
    omega

/-- Shared analytic perturbation core: produces `η > 0` and 20 continued branches `uBranch : Fin 20 → (Fin 7 → ℝ) → Fin 14 → ℝ`
preserving ALL 21 weighted equations, strict 3D non-coplanarity, 14D nondegeneracy, all 190 pairwise cuts,
all disjoint `ndB` edge-pair inequalities, and all definite `tetDet6` signs! -/
private theorem twenty_branches_perturbed_core :
    ∃ (η : ℝ) (uBranch : Fin 20 → (Fin 7 → ℝ) → Fin 14 → ℝ),
      0 < η ∧ η ≤ 1 / 2 ∧
      (∀ k : Fin 20, ∀ m : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) →
        IsNewtonian7CC (gauge14PosM m (uBranch k m)) m (gauge14LamM m (uBranch k m)) ∧
        Strictly3D7 (gauge14PosM m (uBranch k m)) ∧
        (∀ v : Fin 14 → ℝ, (∀ r : Fin 14, ∑ j : Fin 14, gauge14JacM m (uBranch k m) r j * v j = 0) → v = 0) ∧
        0 < totalDistSq7 (gauge14PosM m (uBranch k m))) ∧
      (∀ k : Fin 20, ∀ p1 p2 : Fin 21,
        ((all20Certs k).ndB p1).hi < ((all20Certs k).ndB p2).lo →
        ∀ m m' : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) → (∀ i : Fin 7, |m' i - 1| < η) →
          normDistPair (gauge14PosM m (uBranch k m)) (pair21 p1).1 (pair21 p1).2 <
          normDistPair (gauge14PosM m' (uBranch k m')) (pair21 p2).1 (pair21 p2).2) ∧
      (∀ k : Fin 20, ∀ σ : Equiv.Perm (Fin 7),
        let C := all20Certs k
        let qBI := gauge14PosIvl C.boxIvl
        let baseI := tetDet6Ivl (qBI C.tetIdx.1) (qBI C.tetIdx.2.1) (qBI C.tetIdx.2.2.1) (qBI C.tetIdx.2.2.2)
        let dI := tetDet6Ivl (qBI (σ C.tetIdx.1)) (qBI (σ C.tetIdx.2.1))
                             (qBI (σ C.tetIdx.2.2.1)) (qBI (σ C.tetIdx.2.2.2))
        tetSignCompat baseI dI = false →
        ∀ m m' : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) → (∀ i : Fin 7, |m' i - 1| < η) →
          tetDet6 (gauge14PosM m (uBranch k m) (σ C.tetIdx.1))
                  (gauge14PosM m (uBranch k m) (σ C.tetIdx.2.1))
                  (gauge14PosM m (uBranch k m) (σ C.tetIdx.2.2.1))
                  (gauge14PosM m (uBranch k m) (σ C.tetIdx.2.2.2)) *
          tetDet6 (gauge14PosM m' (uBranch k m') C.tetIdx.1)
                  (gauge14PosM m' (uBranch k m') C.tetIdx.2.1)
                  (gauge14PosM m' (uBranch k m') C.tetIdx.2.2.1)
                  (gauge14PosM m' (uBranch k m') C.tetIdx.2.2.2) < 0) ∧
      (∀ k l : Fin 20, k ≠ l →
        ∀ m m' : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) → (∀ i : Fin 7, |m' i - 1| < η) →
          ¬ AreSimilar7 (gauge14PosM m (uBranch k m)) (gauge14PosM m' (uBranch l m'))) := by
  classical
  have hcont20 : ∀ k : Fin 20, ∃ ustar : Fin 14 → ℝ,
      ustar ∈ closedBox (fun j => ((all20Certs k).x0 j : ℝ)) ((all20Certs k).δ : ℝ) ∧
      ∀ ε > 0, ∃ η > 0, η ≤ 1 / 2 ∧
        ∀ m : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) →
          ∃ u : Fin 14 → ℝ,
            dist u ustar ≤ ε ∧
            IsNewtonian7CC (gauge14PosM m u) m (gauge14LamM m u) ∧
            Strictly3D7 (gauge14PosM m u) ∧
            (∀ v : Fin 14 → ℝ, (∀ r : Fin 14, ∑ j : Fin 14, gauge14JacM m u r j * v j = 0) → v = 0) :=
    fun k => continue_cert_near_equal_mass (all20Certs k) (all20Certs_valid k)
  choose ustar hustar_box hcont_k using hcont20
  let m1 : Fin 7 → ℝ := fun _ => 1
  have hm1_6 : m1 6 ≠ 0 := by simp [m1]
  have hpos_eq : ∀ k : Fin 20, gauge14PosM m1 (ustar k) = gauge14Pos (ustar k) := fun k => by
    ext i d; exact gauge14PosM_one (ustar k) i d
  have hnd_ustar : ∀ k : Fin 20, 0 < totalDistSq7 (gauge14Pos (ustar k)) ∧
      ∀ p : Fin 21, ((all20Certs k).ndB p).Mem (normDistPair (gauge14Pos (ustar k)) (pair21 p).1 (pair21 p).2) :=
    fun k => gauge14Cert_ndB_mem (all20Certs k) (all20Certs_valid k) (hustar_box k)
  have hsep190 : ∀ i j : Fin 20, i.val < j.val →
      pairSeparated7 (all20Certs i).ndB (all20Certs j).ndB (cutWitness20 i j) = true := by
    intro i j hlt
    have h1 := List.all_eq_true.mp all190_pairs_separated i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simpa [hlt] using h2
  -- For each `k : Fin 20`, find open radius `ρ k > 0` around `(m1, ustar k)` preserving all open inequalities
  have hrho : ∀ k : Fin 20, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ m : Fin 7 → ℝ, ∀ u : Fin 14 → ℝ, dist m m1 < ρ → dist u (ustar k) < ρ →
        0 < totalDistSq7 (gauge14PosM m u) ∧
        (∀ p1 p2 : Fin 21, ((all20Certs k).ndB p1).hi < ((all20Certs k).ndB p2).lo →
          let mid : ℝ := ((((all20Certs k).ndB p1).hi : ℝ) + (((all20Certs k).ndB p2).lo : ℝ)) / 2
          normDistPair (gauge14PosM m u) (pair21 p1).1 (pair21 p1).2 < mid ∧
          mid < normDistPair (gauge14PosM m u) (pair21 p2).1 (pair21 p2).2) ∧
        (let C := all20Certs k
         let qBI := gauge14PosIvl C.boxIvl
         let baseI := tetDet6Ivl (qBI C.tetIdx.1) (qBI C.tetIdx.2.1) (qBI C.tetIdx.2.2.1) (qBI C.tetIdx.2.2.2)
         (0 < baseI.lo → 0 < tetDet6 (gauge14PosM m u C.tetIdx.1) (gauge14PosM m u C.tetIdx.2.1)
                                     (gauge14PosM m u C.tetIdx.2.2.1) (gauge14PosM m u C.tetIdx.2.2.2)) ∧
         (baseI.hi < 0 → tetDet6 (gauge14PosM m u C.tetIdx.1) (gauge14PosM m u C.tetIdx.2.1)
                                 (gauge14PosM m u C.tetIdx.2.2.1) (gauge14PosM m u C.tetIdx.2.2.2) < 0) ∧
         (∀ σ : Equiv.Perm (Fin 7),
           let dI := tetDet6Ivl (qBI (σ C.tetIdx.1)) (qBI (σ C.tetIdx.2.1))
                                (qBI (σ C.tetIdx.2.2.1)) (qBI (σ C.tetIdx.2.2.2))
           (dI.hi < 0 → tetDet6 (gauge14PosM m u (σ C.tetIdx.1)) (gauge14PosM m u (σ C.tetIdx.2.1))
                                (gauge14PosM m u (σ C.tetIdx.2.2.1)) (gauge14PosM m u (σ C.tetIdx.2.2.2)) < 0) ∧
           (0 < dI.lo → 0 < tetDet6 (gauge14PosM m u (σ C.tetIdx.1)) (gauge14PosM m u (σ C.tetIdx.2.1))
                                    (gauge14PosM m u (σ C.tetIdx.2.2.1)) (gauge14PosM m u (σ C.tetIdx.2.2.2))))) ∧
        (∀ i j : Fin 20, i.val < j.val → ∀ p : Fin 21,
          (((all20Certs k).ndB p).hi < cutWitness20 i j →
            normDistPair (gauge14PosM m u) (pair21 p).1 (pair21 p).2 < cutShift i j) ∧
          (cutWitness20 i j ≤ ((all20Certs k).ndB p).lo →
            cutShift i j < normDistPair (gauge14PosM m u) (pair21 p).1 (pair21 p).2)) := by
    intro k
    let C := all20Certs k
    let qBI := gauge14PosIvl C.boxIvl
    let baseI := tetDet6Ivl (qBI C.tetIdx.1) (qBI C.tetIdx.2.1) (qBI C.tetIdx.2.2.1) (qBI C.tetIdx.2.2.2)
    have htot0 : 0 < totalDistSq7 (gauge14PosM m1 (ustar k)) := by rw [hpos_eq k]; exact (hnd_ustar k).1
    have hbox_mem : ∀ r : Fin 14, (C.boxIvl r).Mem (ustar k r) := fun r => by
      have hk := abs_le.mp (hustar_box k r)
      simp only [Gauge14Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hq_mem : ∀ a d, (qBI a d).Mem (gauge14Pos (ustar k) a d) := fun a d => gauge14PosIvl_sound hbox_mem a d
    have hev1 : ∀ᶠ z in nhds (m1, ustar k), 0 < totalDistSq7 (gauge14PosM z.1 z.2) :=
      (continuousAt_totalDistSq7_gauge14PosM m1 (ustar k) hm1_6).eventually (lt_mem_nhds htot0)
    have hev2 : ∀ᶠ z in nhds (m1, ustar k), ∀ p1 p2 : Fin 21,
        (C.ndB p1).hi < (C.ndB p2).lo →
        let mid : ℝ := (((C.ndB p1).hi : ℝ) + ((C.ndB p2).lo : ℝ)) / 2
        normDistPair (gauge14PosM z.1 z.2) (pair21 p1).1 (pair21 p1).2 < mid ∧
        mid < normDistPair (gauge14PosM z.1 z.2) (pair21 p2).1 (pair21 p2).2 := by
      rw [Filter.eventually_all]; intro p1; rw [Filter.eventually_all]; intro p2
      by_cases hlt : (C.ndB p1).hi < (C.ndB p2).lo
      · let mid : ℝ := (((C.ndB p1).hi : ℝ) + ((C.ndB p2).lo : ℝ)) / 2
        have hltR : ((C.ndB p1).hi : ℝ) < ((C.ndB p2).lo : ℝ) := by exact_mod_cast hlt
        have hm1 : normDistPair (gauge14PosM m1 (ustar k)) (pair21 p1).1 (pair21 p1).2 < mid := by
          rw [hpos_eq k]; dsimp only [mid]; linarith [((hnd_ustar k).2 p1).2]
        have hm2 : mid < normDistPair (gauge14PosM m1 (ustar k)) (pair21 p2).1 (pair21 p2).2 := by
          rw [hpos_eq k]; dsimp only [mid]; linarith [((hnd_ustar k).2 p2).1]
        have ha := (continuousAt_normDistPair_gauge14PosM m1 (ustar k) hm1_6 htot0 (pair21 p1).1 (pair21 p1).2).eventually (gt_mem_nhds hm1)
        have hb := (continuousAt_normDistPair_gauge14PosM m1 (ustar k) hm1_6 htot0 (pair21 p2).1 (pair21 p2).2).eventually (lt_mem_nhds hm2)
        exact (ha.and hb).mono fun z hz _ => hz
      · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
    have hev3a : ∀ᶠ z in nhds (m1, ustar k), 0 < baseI.lo →
        0 < tetDet6 (gauge14PosM z.1 z.2 C.tetIdx.1) (gauge14PosM z.1 z.2 C.tetIdx.2.1)
                    (gauge14PosM z.1 z.2 C.tetIdx.2.2.1) (gauge14PosM z.1 z.2 C.tetIdx.2.2.2) := by
      by_cases h : 0 < baseI.lo
      · have hpos : 0 < tetDet6 (gauge14PosM m1 (ustar k) C.tetIdx.1) (gauge14PosM m1 (ustar k) C.tetIdx.2.1)
                                (gauge14PosM m1 (ustar k) C.tetIdx.2.2.1) (gauge14PosM m1 (ustar k) C.tetIdx.2.2.2) := by
          rw [hpos_eq k]
          have hmem := tetDet6Ivl_sound (hq_mem C.tetIdx.1) (hq_mem C.tetIdx.2.1) (hq_mem C.tetIdx.2.2.1) (hq_mem C.tetIdx.2.2.2)
          have hR : (0 : ℝ) < (baseI.lo : ℝ) := by exact_mod_cast h
          exact lt_of_lt_of_le hR hmem.1
        exact ((continuousAt_tetDet6_gauge14PosM m1 (ustar k) hm1_6 C.tetIdx.1 C.tetIdx.2.1 C.tetIdx.2.2.1 C.tetIdx.2.2.2).eventually
          (lt_mem_nhds hpos)).mono fun _ hz _ => hz
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
    have hev3b : ∀ᶠ z in nhds (m1, ustar k), baseI.hi < 0 →
        tetDet6 (gauge14PosM z.1 z.2 C.tetIdx.1) (gauge14PosM z.1 z.2 C.tetIdx.2.1)
                (gauge14PosM z.1 z.2 C.tetIdx.2.2.1) (gauge14PosM z.1 z.2 C.tetIdx.2.2.2) < 0 := by
      by_cases h : baseI.hi < 0
      · have hneg : tetDet6 (gauge14PosM m1 (ustar k) C.tetIdx.1) (gauge14PosM m1 (ustar k) C.tetIdx.2.1)
                            (gauge14PosM m1 (ustar k) C.tetIdx.2.2.1) (gauge14PosM m1 (ustar k) C.tetIdx.2.2.2) < 0 := by
          rw [hpos_eq k]
          have hmem := tetDet6Ivl_sound (hq_mem C.tetIdx.1) (hq_mem C.tetIdx.2.1) (hq_mem C.tetIdx.2.2.1) (hq_mem C.tetIdx.2.2.2)
          have hR : (baseI.hi : ℝ) < 0 := by exact_mod_cast h
          exact lt_of_le_of_lt hmem.2 hR
        exact ((continuousAt_tetDet6_gauge14PosM m1 (ustar k) hm1_6 C.tetIdx.1 C.tetIdx.2.1 C.tetIdx.2.2.1 C.tetIdx.2.2.2).eventually
          (gt_mem_nhds hneg)).mono fun _ hz _ => hz
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
    have hev3c : ∀ᶠ z in nhds (m1, ustar k), ∀ σ : Equiv.Perm (Fin 7),
        let dI := tetDet6Ivl (qBI (σ C.tetIdx.1)) (qBI (σ C.tetIdx.2.1))
                             (qBI (σ C.tetIdx.2.2.1)) (qBI (σ C.tetIdx.2.2.2))
        (dI.hi < 0 → tetDet6 (gauge14PosM z.1 z.2 (σ C.tetIdx.1)) (gauge14PosM z.1 z.2 (σ C.tetIdx.2.1))
                             (gauge14PosM z.1 z.2 (σ C.tetIdx.2.2.1)) (gauge14PosM z.1 z.2 (σ C.tetIdx.2.2.2)) < 0) ∧
        (0 < dI.lo → 0 < tetDet6 (gauge14PosM z.1 z.2 (σ C.tetIdx.1)) (gauge14PosM z.1 z.2 (σ C.tetIdx.2.1))
                                 (gauge14PosM z.1 z.2 (σ C.tetIdx.2.2.1)) (gauge14PosM z.1 z.2 (σ C.tetIdx.2.2.2))) := by
      rw [Filter.eventually_all]; intro σ
      let dI := tetDet6Ivl (qBI (σ C.tetIdx.1)) (qBI (σ C.tetIdx.2.1))
                           (qBI (σ C.tetIdx.2.2.1)) (qBI (σ C.tetIdx.2.2.2))
      have hmem := tetDet6Ivl_sound (hq_mem (σ C.tetIdx.1)) (hq_mem (σ C.tetIdx.2.1)) (hq_mem (σ C.tetIdx.2.2.1)) (hq_mem (σ C.tetIdx.2.2.2))
      have hcont := continuousAt_tetDet6_gauge14PosM m1 (ustar k) hm1_6 (σ C.tetIdx.1) (σ C.tetIdx.2.1) (σ C.tetIdx.2.2.1) (σ C.tetIdx.2.2.2)
      have h1 : ∀ᶠ z in nhds (m1, ustar k), dI.hi < 0 →
          tetDet6 (gauge14PosM z.1 z.2 (σ C.tetIdx.1)) (gauge14PosM z.1 z.2 (σ C.tetIdx.2.1))
                  (gauge14PosM z.1 z.2 (σ C.tetIdx.2.2.1)) (gauge14PosM z.1 z.2 (σ C.tetIdx.2.2.2)) < 0 := by
        by_cases h : dI.hi < 0
        · have hneg : tetDet6 (gauge14PosM m1 (ustar k) (σ C.tetIdx.1)) (gauge14PosM m1 (ustar k) (σ C.tetIdx.2.1))
                              (gauge14PosM m1 (ustar k) (σ C.tetIdx.2.2.1)) (gauge14PosM m1 (ustar k) (σ C.tetIdx.2.2.2)) < 0 := by
            rw [hpos_eq k]; have hR : (dI.hi : ℝ) < 0 := by exact_mod_cast h
            exact lt_of_le_of_lt hmem.2 hR
          exact (hcont.eventually (gt_mem_nhds hneg)).mono fun _ hz _ => hz
        · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
      have h2 : ∀ᶠ z in nhds (m1, ustar k), 0 < dI.lo →
          0 < tetDet6 (gauge14PosM z.1 z.2 (σ C.tetIdx.1)) (gauge14PosM z.1 z.2 (σ C.tetIdx.2.1))
                      (gauge14PosM z.1 z.2 (σ C.tetIdx.2.2.1)) (gauge14PosM z.1 z.2 (σ C.tetIdx.2.2.2)) := by
        by_cases h : 0 < dI.lo
        · have hpos : 0 < tetDet6 (gauge14PosM m1 (ustar k) (σ C.tetIdx.1)) (gauge14PosM m1 (ustar k) (σ C.tetIdx.2.1))
                                  (gauge14PosM m1 (ustar k) (σ C.tetIdx.2.2.1)) (gauge14PosM m1 (ustar k) (σ C.tetIdx.2.2.2)) := by
            rw [hpos_eq k]; have hR : (0 : ℝ) < (dI.lo : ℝ) := by exact_mod_cast h
            exact lt_of_lt_of_le hR hmem.1
          exact (hcont.eventually (lt_mem_nhds hpos)).mono fun _ hz _ => hz
        · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
      exact h1.and h2
    have hev4 : ∀ᶠ z in nhds (m1, ustar k), ∀ i j : Fin 20, i.val < j.val → ∀ p : Fin 21,
        ((C.ndB p).hi < cutWitness20 i j → normDistPair (gauge14PosM z.1 z.2) (pair21 p).1 (pair21 p).2 < cutShift i j) ∧
        (cutWitness20 i j ≤ (C.ndB p).lo → cutShift i j < normDistPair (gauge14PosM z.1 z.2) (pair21 p).1 (pair21 p).2) := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      by_cases hij : i.val < j.val
      · have hsep_ij := hsep190 i j hij
        unfold pairSeparated7 at hsep_ij
        have ht_pos : 0 < cutWitness20 i j := of_decide_eq_true (Bool.and_eq_true_iff.mp hsep_ij).1
        have ⟨_, _, hcs_hi, hcs_lo⟩ := cutShift_props ht_pos
        have hall : ∀ᶠ z in nhds (m1, ustar k), ∀ p : Fin 21,
            ((C.ndB p).hi < cutWitness20 i j → normDistPair (gauge14PosM z.1 z.2) (pair21 p).1 (pair21 p).2 < cutShift i j) ∧
            (cutWitness20 i j ≤ (C.ndB p).lo → cutShift i j < normDistPair (gauge14PosM z.1 z.2) (pair21 p).1 (pair21 p).2) := by
          rw [Filter.eventually_all]; intro p
          have hcont := continuousAt_normDistPair_gauge14PosM m1 (ustar k) hm1_6 htot0 (pair21 p).1 (pair21 p).2
          have h1 : ∀ᶠ z in nhds (m1, ustar k), (C.ndB p).hi < cutWitness20 i j →
              normDistPair (gauge14PosM z.1 z.2) (pair21 p).1 (pair21 p).2 < cutShift i j := by
            by_cases hlt : (C.ndB p).hi < cutWitness20 i j
            · have h0 : normDistPair (gauge14PosM m1 (ustar k)) (pair21 p).1 (pair21 p).2 < cutShift i j := by
                rw [hpos_eq k]; exact lt_of_le_of_lt ((hnd_ustar k).2 p).2 (hcs_hi k p hlt)
              exact (hcont.eventually (gt_mem_nhds h0)).mono fun _ hz _ => hz
            · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
          have h2 : ∀ᶠ z in nhds (m1, ustar k), cutWitness20 i j ≤ (C.ndB p).lo →
              cutShift i j < normDistPair (gauge14PosM z.1 z.2) (pair21 p).1 (pair21 p).2 := by
            by_cases hge : cutWitness20 i j ≤ (C.ndB p).lo
            · have h0 : cutShift i j < normDistPair (gauge14PosM m1 (ustar k)) (pair21 p).1 (pair21 p).2 := by
                rw [hpos_eq k]; exact lt_of_lt_of_le (hcs_lo k p hge) ((hnd_ustar k).2 p).1
              exact (hcont.eventually (lt_mem_nhds h0)).mono fun _ hz _ => hz
            · exact Filter.Eventually.of_forall fun _ h => absurd h hge
          exact h1.and h2
        exact hall.mono fun _ hz _ => hz
      · exact Filter.Eventually.of_forall fun _ h => absurd h hij
    have hev_all := hev1.and (hev2.and (hev3a.and (hev3b.and (hev3c.and hev4))))
    rw [Metric.eventually_nhds_iff] at hev_all
    rcases hev_all with ⟨ρ, hρ_pos, hρ⟩
    refine ⟨ρ, hρ_pos, fun m u hm hu => ?_⟩
    have hdist : dist (m, u) (m1, ustar k) < ρ := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hm, hu⟩
    have h := hρ hdist
    exact ⟨h.1, h.2.1, ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩
  choose ρ hρ_pos hρ_spec using hrho
  -- For each `k : Fin 20`, invoke `hcont_k k (ρ k / 2)` to get `η_k > 0`
  have heta_k : ∀ k : Fin 20, ∃ ηk > 0, ηk ≤ 1 / 2 ∧
      ∀ m : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < ηk) →
        ∃ u : Fin 14 → ℝ,
          dist u (ustar k) ≤ ρ k / 2 ∧
          IsNewtonian7CC (gauge14PosM m u) m (gauge14LamM m u) ∧
          Strictly3D7 (gauge14PosM m u) ∧
          (∀ v : Fin 14 → ℝ, (∀ r : Fin 14, ∑ j : Fin 14, gauge14JacM m u r j * v j = 0) → v = 0) :=
    fun k => hcont_k k (ρ k / 2) (half_pos (hρ_pos k))
  choose ηk hηk_pos hηk_half hηk_ex using heta_k
  -- Take global `η = min_{k : Fin 20} min (ηk k) (ρ k)` > 0
  let η : ℝ := (Finset.univ : Finset (Fin 20)).inf' Finset.univ_nonempty (fun k => min (ηk k) (ρ k))
  have hη_pos : 0 < η := by
    rw [Finset.lt_inf'_iff]; intro k _; exact lt_min (hηk_pos k) (hρ_pos k)
  have hη_le_ηk : ∀ k : Fin 20, η ≤ ηk k := fun k =>
    le_trans (Finset.inf'_le _ (Finset.mem_univ k)) (min_le_left _ _)
  have hη_le_ρ : ∀ k : Fin 20, η ≤ ρ k := fun k =>
    le_trans (Finset.inf'_le _ (Finset.mem_univ k)) (min_le_right _ _)
  have hη_half : η ≤ 1 / 2 := le_trans (hη_le_ηk 0) (hηk_half 0)
  -- Choose `uBranch k m` for every `k` and `m`
  have hbranch_ex : ∀ (k : Fin 20) (m : Fin 7 → ℝ),
      ∃ u : Fin 14 → ℝ,
        (∀ i : Fin 7, |m i - 1| < η) →
          dist u (ustar k) ≤ ρ k / 2 ∧
          IsNewtonian7CC (gauge14PosM m u) m (gauge14LamM m u) ∧
          Strictly3D7 (gauge14PosM m u) ∧
          (∀ v : Fin 14 → ℝ, (∀ r : Fin 14, ∑ j : Fin 14, gauge14JacM m u r j * v j = 0) → v = 0) := by
    intro k m
    by_cases hm : ∀ i : Fin 7, |m i - 1| < η
    · rcases hηk_ex k m (fun i => lt_of_lt_of_le (hm i) (hη_le_ηk k)) with ⟨u, hu⟩
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose uBranch huBranch using hbranch_ex
  have hdist_m : ∀ k : Fin 20, ∀ m : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) → dist m m1 < ρ k := by
    intro k m hm
    have h1 : dist m m1 < η := by
      rw [dist_pi_lt_iff hη_pos]; intro i; simpa [m1, Real.dist_eq] using hm i
    exact lt_of_lt_of_le h1 (hη_le_ρ k)
  have hdist_u : ∀ k : Fin 20, ∀ m : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) → dist (uBranch k m) (ustar k) < ρ k := by
    intro k m hm
    have hle := (huBranch k m hm).1
    linarith [hρ_pos k]
  refine ⟨η, uBranch, hη_pos, hη_half, ?_, ?_, ?_, ?_⟩
  · intro k m hm
    have hbr := huBranch k m hm
    have hsp := hρ_spec k m (uBranch k m) (hdist_m k m hm) (hdist_u k m hm)
    exact ⟨hbr.2.1, hbr.2.2.1, hbr.2.2.2, hsp.1⟩
  · intro k p1 p2 hlt m m' hm hm'
    have hsp1 := (hρ_spec k m (uBranch k m) (hdist_m k m hm) (hdist_u k m hm)).2.1 p1 p2 hlt
    have hsp2 := (hρ_spec k m' (uBranch k m') (hdist_m k m' hm') (hdist_u k m' hm')).2.1 p1 p2 hlt
    exact lt_trans hsp1.1 hsp2.2
  · intro k σ C qBI baseI dI hfalse m m' hm hm'
    have hsp1 := (hρ_spec k m (uBranch k m) (hdist_m k m hm) (hdist_u k m hm)).2.2.1
    have hsp2 := (hρ_spec k m' (uBranch k m') (hdist_m k m' hm') (hdist_u k m' hm')).2.2.1
    unfold tetSignCompat at hfalse
    split_ifs at hfalse with hpos hneg
    · have hbase_pos : 0 < baseI.lo := of_decide_eq_true hpos
      have hd_neg : dI.hi < 0 := by
        have hnot : ¬ (0 ≤ dI.hi) := by intro h; exact Bool.false_ne_true (hfalse.symm.trans (decide_eq_true h))
        exact lt_of_not_ge hnot
      have h1 := (hsp1.2.2 σ).1 hd_neg
      have h2 := hsp2.1 hbase_pos
      exact mul_neg_of_neg_of_pos h1 h2
    · have hbase_neg : baseI.hi < 0 := of_decide_eq_true hneg
      have hd_pos : 0 < dI.lo := by
        have hnot : ¬ (dI.lo ≤ 0) := by intro h; exact Bool.false_ne_true (hfalse.symm.trans (decide_eq_true h))
        exact lt_of_not_ge hnot
      have h1 := (hsp1.2.2 σ).2 hd_pos
      have h2 := hsp2.2.1 hbase_neg
      exact mul_neg_of_pos_of_neg h1 h2
  · -- Pairwise `AreSimilar7` separation across `k ≠ l` via shifted cut `cutShift`
    have hsep_lt : ∀ (i j : Fin 20), i.val < j.val →
        ∀ m m' : Fin 7 → ℝ, (∀ a : Fin 7, |m a - 1| < η) → (∀ a : Fin 7, |m' a - 1| < η) →
          ¬ AreSimilar7 (gauge14PosM m (uBranch i m)) (gauge14PosM m' (uBranch j m')) := by
      intro i j hij m m' hm hm' hsim
      have hsep_ij := hsep190 i j hij
      unfold pairSeparated7 at hsep_ij
      rcases Bool.and_eq_true_iff.mp hsep_ij with ⟨ht_b, hcmp_b⟩
      have ht_pos : 0 < cutWitness20 i j := of_decide_eq_true ht_b
      have ⟨ht'_pos, _, _, _⟩ := cutShift_props ht_pos
      have hsp_i := hρ_spec i m (uBranch i m) (hdist_m i m hm) (hdist_u i m hm)
      have hsp_j := hρ_spec j m' (uBranch j m') (hdist_m j m' hm') (hdist_u j m' hm')
      have hbi := card_lt_bounds_of_strict ht'_pos
        (fun p hp => (hsp_i.2.2.2 i j hij p).1 hp) (fun p hp => (hsp_i.2.2.2 i j hij p).2 hp)
      have hbj := card_lt_bounds_of_strict ht'_pos
        (fun p hp => (hsp_j.2.2.2 i j hij p).1 hp) (fun p hp => (hsp_j.2.2.2 i j hij p).2 hp)
      have heq := areSimilar7_card_lt_eq hsim hsp_j.1 (cutShift i j)
      change ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ab =>
                normDistPair (gauge14PosM m (uBranch i m)) ab.1 ab.2 < cutShift i j).card =
             ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ab =>
                normDistPair (gauge14PosM m' (uBranch j m')) ab.1 ab.2 < cutShift i j).card at heq
      rcases Bool.or_eq_true_iff.mp hcmp_b with h1 | h2
      · have hlt := of_decide_eq_true h1; omega
      · have hlt := of_decide_eq_true h2; omega
    intro k l hne m m' hm hm'
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hsep_lt k l hlt m m' hm hm'
    · intro hsim; exact hsep_lt l k hgt m' m hm' hm (areSimilar7_symm hsim)

/-- **Perturbation Theorem 1 (20 Unlabeled Classes Near Equal Masses):**
There exists an open neighborhood of the equal-mass point `(1, ..., 1)` in which every mass
vector `m` admits at least 20 pairwise non-similar (modulo scaling, `O(3)`, translations, and
`S_7`), strictly 3D, 14D-nondegenerate spatial 7-body central configurations. -/
theorem perturbation_20_non_similar_near_equal_mass :
    ∃ η : ℝ, 0 < η ∧
      ∀ m : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) →
        ∃ u : Fin 20 → Fin 14 → ℝ,
          (∀ k : Fin 20, IsNewtonian7CC (gauge14PosM m (u k)) m (gauge14LamM m (u k))) ∧
          (∀ k : Fin 20, Strictly3D7 (gauge14PosM m (u k))) ∧
          (∀ k : Fin 20, ∀ v : Fin 14 → ℝ,
            (∀ r : Fin 14, ∑ j : Fin 14, gauge14JacM m (u k) r j * v j = 0) → v = 0) ∧
          (∀ k l : Fin 20, k ≠ l → ¬ AreSimilar7 (gauge14PosM m (u k)) (gauge14PosM m (u l))) := by
  rcases twenty_branches_perturbed_core with ⟨η, uBranch, hη_pos, _, hbase, _, _, hsep⟩
  refine ⟨η, hη_pos, fun m hm => ⟨fun k => uBranch k m, ?_, ?_, ?_, ?_⟩⟩
  · exact fun k => (hbase k m hm).1
  · exact fun k => (hbase k m hm).2.1
  · exact fun k => (hbase k m hm).2.2.1
  · exact fun k l hne => hsep k l hne m m hm hm

/-- **Perturbation Theorem 2 (20,475 Labeled Configurations mod O(3) Near Equal Masses):**
There exists `η > 0` such that for EVERY mass vector `m : Fin 7 → ℝ` with `|m i - 1| < η`,
there exist at least **20,475** strictly 3D spatial 7-body central configurations solving
all 21 weighted Cartesian Newtonian equations (`IsNewtonian7CC`), pairwise non-similar
modulo uniform scaling, arbitrary `O(3)` isometries, and translations (with fixed labels). -/
theorem perturbation_20475_labeled_O3_near_equal_mass :
    ∃ η : ℝ, 0 < η ∧
      ∀ m : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) →
        ∃ (q : Fin 20475 → Fin 7 → Fin 3 → ℝ) (lam : Fin 20475 → ℝ),
          (∀ a : Fin 20475, IsNewtonian7CC (q a) m (lam a)) ∧
          (∀ a : Fin 20475, Strictly3D7 (q a)) ∧
          (∀ a b : Fin 20475, a ≠ b → ¬ AreLabeledSimilarO3 (q a) (q b)) := by
  classical
  rcases twenty_branches_perturbed_core with ⟨η, uBranch, hη_pos, _, hbase, hdisj, _, hsep⟩
  refine ⟨η, hη_pos, fun m hm => ?_⟩
  let qOrbit : Fin 20 → Equiv.Perm (Fin 7) → Fin 7 → Fin 3 → ℝ :=
    fun k σ i => gauge14PosM (fun a => m (σ.symm a)) (uBranch k (fun a => m (σ.symm a))) (σ i)
  let lamOrbit : Fin 20 → Equiv.Perm (Fin 7) → ℝ :=
    fun k σ => gauge14LamM (fun a => m (σ.symm a)) (uBranch k (fun a => m (σ.symm a)))
  have hm_perm : ∀ σ : Equiv.Perm (Fin 7), ∀ a : Fin 7, |m (σ.symm a) - 1| < η :=
    fun σ a => hm (σ.symm a)
  -- For each `k : Fin 20`, pick an `AreLabeledSimilarO3`-independent set `S k ⊆ S_7` of size `≥ 5040 / symOrderO3 k`
  have hSk : ∀ k : Fin 20, ∃ S : Finset (Equiv.Perm (Fin 7)),
      (∀ σ1 ∈ S, ∀ σ2 ∈ S, σ1 ≠ σ2 → ¬ AreLabeledSimilarO3 (qOrbit k σ1) (qOrbit k σ2)) ∧
      5040 / symOrderO3 k ≤ S.card := by
    intro k
    let R : Equiv.Perm (Fin 7) → Equiv.Perm (Fin 7) → Prop :=
      fun σ1 σ2 => AreLabeledSimilarO3 (qOrbit k σ1) (qOrbit k σ2)
    have hdeg : ∀ σ1 ∈ (Finset.univ : Finset (Equiv.Perm (Fin 7))),
        ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (R σ1)).card ≤ symOrderO3 k := by
      intro σ1 _
      -- Map `σ2 ↦ σ2 * σ1⁻¹`; if `R σ1 σ2` holds then `τ := σ2 * σ1⁻¹` must preserve all `ndB` overlaps!
      have hsub : ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (R σ1)).image (fun σ2 => σ2 * σ1⁻¹) ⊆
          (Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (fun τ =>
            ∀ a b : Fin 7, pairCompat (all20Certs k).ndB a b (τ a) (τ b) = true) := by
        intro τ hτ
        rcases Finset.mem_image.mp hτ with ⟨σ2, hσ2, rfl⟩
        have hsim : AreLabeledSimilarO3 (qOrbit k σ1) (qOrbit k σ2) := (Finset.mem_filter.mp hσ2).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun a b => ?_⟩
        -- Use `normDistPair` invariance at `(σ1⁻¹ a, σ1⁻¹ b)`
        have htot_inv : ∀ σ : Equiv.Perm (Fin 7),
            totalDistSq7 (qOrbit k σ) = totalDistSq7 (gauge14PosM (fun c => m (σ.symm c)) (uBranch k (fun c => m (σ.symm c)))) := by
          intro σ; unfold totalDistSq7 qOrbit
          exact Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => rfl
        have htot2 : 0 < totalDistSq7 (qOrbit k σ2) := by
          rw [htot_inv σ2]; exact (hbase k (fun c => m (σ2.symm c)) (hm_perm σ2)).2.2.2
        have hnd_eq := normDistPair_eq_of_labeledO3 hsim htot2 (σ1.symm a) (σ1.symm b)
        unfold normDistPair at hnd_eq
        rw [htot_inv σ1, htot_inv σ2] at hnd_eq
        simp only [qOrbit, Equiv.apply_symm_apply] at hnd_eq
        have hnd_val : normDistPair (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c)))) a b =
            normDistPair (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c)))) ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) b) := by
          simpa [normDistPair, Equiv.Perm.mul_apply] using hnd_eq
        unfold pairCompat
        cases h1 : pair21Idx a b with
        | none =>
          have hab : a = b := (pair21Idx_none_iff a b).mp h1
          subst hab
          have h2 : pair21Idx ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) a) = none := (pair21Idx_none_iff _ _).mpr rfl
          rw [h2]
        | some p1 =>
          have hab : a ≠ b := fun h => by rw [(pair21Idx_none_iff a b).mpr h] at h1; cases h1
          have hne2 : (σ2 * σ1⁻¹) a ≠ (σ2 * σ1⁻¹) b := fun h => hab ((σ2 * σ1⁻¹).injective h)
          cases h2 : pair21Idx ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) b) with
          | none => exact absurd ((pair21Idx_none_iff _ _).mp h2) hne2
          | some p2 =>
            -- Rewrite `hnd_val` using `pair21 p1` and `pair21 p2`
            have he1 : normDistPair (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c)))) a b =
                normDistPair (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c)))) (pair21 p1).1 (pair21 p1).2 := by
              unfold normDistPair; rw [pair21Idx_some_distSq _ a b p1 h1]
            have he2 : normDistPair (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c)))) ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) b) =
                normDistPair (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c)))) (pair21 p2).1 (pair21 p2).2 := by
              unfold normDistPair; rw [pair21Idx_some_distSq _ _ _ p2 h2]
            rw [he1, he2] at hnd_val
            unfold ndOverlap
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            constructor
            · by_contra hgt
              have hlt : ((all20Certs k).ndB p2).hi < ((all20Certs k).ndB p1).lo := lt_of_not_ge hgt
              have hstrict := hdisj k p2 p1 hlt (fun c => m (σ2.symm c)) (fun c => m (σ1.symm c)) (hm_perm σ2) (hm_perm σ1)
              linarith
            · by_contra hgt
              have hlt : ((all20Certs k).ndB p1).hi < ((all20Certs k).ndB p2).lo := lt_of_not_ge hgt
              have hstrict := hdisj k p1 p2 hlt (fun c => m (σ1.symm c)) (fun c => m (σ2.symm c)) (hm_perm σ1) (hm_perm σ2)
              linarith
      have hinj : Function.Injective (fun σ2 : Equiv.Perm (Fin 7) => σ2 * σ1⁻¹) :=
        mul_left_injective σ1⁻¹
      calc ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (R σ1)).card
          = (((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (R σ1)).image (fun σ2 => σ2 * σ1⁻¹)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (fun τ =>
              ∀ a b : Fin 7, pairCompat (all20Certs k).ndB a b (τ a) (τ b) = true)).card :=
            Finset.card_le_card hsub
        _ ≤ symOrderO3 k := card_compat_O3_le k
    rcases exists_independent_subset_of_deg_le R (fun σ => areLabeledSimilarO3_refl _)
        (fun _ _ h => areLabeledSimilarO3_symm h) (symOrderO3 k) Finset.univ hdeg with
      ⟨S, _, hS_ind, hS_mul⟩
    have hcard_S7 : (Finset.univ : Finset (Equiv.Perm (Fin 7))).card = 5040 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    rw [hcard_S7] at hS_mul
    have hd_pos : 0 < symOrderO3 k := by fin_cases k <;> decide
    have hdiv : 5040 / symOrderO3 k ≤ S.card := by
      exact Nat.div_le_of_le_mul (by rwa [mul_comm])
    exact ⟨S, hS_ind, hdiv⟩
  choose Sk hSk_ind hSk_card using hSk
  let allPairs : Finset ((k : Fin 20) × Equiv.Perm (Fin 7)) := Finset.univ.sigma Sk
  have hcard_ge : 20475 ≤ allPairs.card := by
    rw [Finset.card_sigma, ← sum_orbit_O3]
    exact Finset.sum_le_sum fun k _ => hSk_card k
  let e := allPairs.equivFin
  let pick : Fin 20475 → (k : Fin 20) × Equiv.Perm (Fin 7) :=
    fun a => (e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩).val
  have hpick_mem : ∀ a : Fin 20475, pick a ∈ allPairs :=
    fun a => (e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩).property
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    have hsub : e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩ = e.symm ⟨b.val, lt_of_lt_of_le b.isLt hcard_ge⟩ :=
      Subtype.ext hab
    have hfin := e.symm.injective hsub
    have hval : a.val = b.val := congrArg (fun x : Fin allPairs.card => x.val) hfin
    exact Fin.ext hval
  refine ⟨fun a => qOrbit (pick a).1 (pick a).2, fun a => lamOrbit (pick a).1 (pick a).2, ?_, ?_, ?_⟩
  · intro a
    exact isNewtonian7CC_comp_perm (pick a).2 (hbase (pick a).1 _ (hm_perm (pick a).2)).1
  · intro a
    exact strictly3D7_comp_perm (pick a).2 (hbase (pick a).1 _ (hm_perm (pick a).2)).2.1
  · intro a b hne hsim
    have hpne : pick a ≠ pick b := fun h => hne (hpick_inj h)
    by_cases hk : (pick a).1 = (pick b).1
    · change AreLabeledSimilarO3 (qOrbit (pick a).1 (pick a).2) (qOrbit (pick b).1 (pick b).2) at hsim
      rcases pa : pick a with ⟨k1, σ1⟩
      rcases pb : pick b with ⟨k2, σ2⟩
      rw [pa, pb] at hk hsim hpne
      dsimp only at hk; subst hk
      have hσne : σ1 ≠ σ2 := fun h => hpne (by subst h; rfl)
      have h1 : σ1 ∈ Sk k1 := (Finset.mem_sigma.mp (pa ▸ hpick_mem a)).2
      have h2 : σ2 ∈ Sk k1 := (Finset.mem_sigma.mp (pb ▸ hpick_mem b)).2
      exact hSk_ind k1 σ1 h1 σ2 h2 hσne hsim
    · -- Different branches `k1 ≠ k2`: `AreLabeledSimilarO3` implies `AreSimilar7` of underlying gauge positions!
      rcases hsim with ⟨s, hs, hd⟩
      have hsim7 : AreSimilar7
          (gauge14PosM (fun c => m ((pick a).2.symm c)) (uBranch (pick a).1 (fun c => m ((pick a).2.symm c))))
          (gauge14PosM (fun c => m ((pick b).2.symm c)) (uBranch (pick b).1 (fun c => m ((pick b).2.symm c)))) := by
        refine ⟨s, (pick a).2 * (pick b).2⁻¹, hs, fun i j => ?_⟩
        have h := hd ((pick b).2.symm i) ((pick b).2.symm j)
        simpa [qOrbit, Equiv.Perm.mul_apply] using h
      exact hsep (pick a).1 (pick b).1 hk _ _ (hm_perm (pick a).2) (hm_perm (pick b).2) hsim7

/-- **Perturbation Theorem 3 (40,950 Oriented Labeled Configurations mod SO(3) Near Equal Masses):**
There exists `η > 0` such that for EVERY mass vector `m : Fin 7 → ℝ` with `|m i - 1| < η`,
there exist at least **40,950** strictly 3D spatial 7-body central configurations solving
all 21 weighted Cartesian Newtonian equations (`IsNewtonian7CC`), pairwise non-similar
modulo uniform scaling, proper rotations `SO(3)`, and translations (with fixed labels). -/
theorem perturbation_40950_labeled_SO3_near_equal_mass :
    ∃ η : ℝ, 0 < η ∧
      ∀ m : Fin 7 → ℝ, (∀ i : Fin 7, |m i - 1| < η) →
        ∃ (q : Fin 40950 → Fin 7 → Fin 3 → ℝ) (lam : Fin 40950 → ℝ),
          (∀ a : Fin 40950, IsNewtonian7CC (q a) m (lam a)) ∧
          (∀ a : Fin 40950, Strictly3D7 (q a)) ∧
          (∀ a b : Fin 40950, a ≠ b → ¬ AreLabeledSimilarSO3 (q a) (q b)) := by
  classical
  rcases twenty_branches_perturbed_core with ⟨η, uBranch, hη_pos, _, hbase, hdisj, hsign, hsep⟩
  refine ⟨η, hη_pos, fun m hm => ?_⟩
  let qOrbit : Fin 20 → Equiv.Perm (Fin 7) → Fin 7 → Fin 3 → ℝ :=
    fun k σ i => gauge14PosM (fun a => m (σ.symm a)) (uBranch k (fun a => m (σ.symm a))) (σ i)
  let lamOrbit : Fin 20 → Equiv.Perm (Fin 7) → ℝ :=
    fun k σ => gauge14LamM (fun a => m (σ.symm a)) (uBranch k (fun a => m (σ.symm a)))
  have hm_perm : ∀ σ : Equiv.Perm (Fin 7), ∀ a : Fin 7, |m (σ.symm a) - 1| < η :=
    fun σ a => hm (σ.symm a)
  have hSk : ∀ k : Fin 20, ∃ S : Finset (Equiv.Perm (Fin 7)),
      (∀ σ1 ∈ S, ∀ σ2 ∈ S, σ1 ≠ σ2 → ¬ AreLabeledSimilarSO3 (qOrbit k σ1) (qOrbit k σ2)) ∧
      5040 / symOrderSO3 k ≤ S.card := by
    intro k
    let C := all20Certs k
    let qBI := gauge14PosIvl C.boxIvl
    let baseI := tetDet6Ivl (qBI C.tetIdx.1) (qBI C.tetIdx.2.1) (qBI C.tetIdx.2.2.1) (qBI C.tetIdx.2.2.2)
    let R : Equiv.Perm (Fin 7) → Equiv.Perm (Fin 7) → Prop :=
      fun σ1 σ2 => AreLabeledSimilarSO3 (qOrbit k σ1) (qOrbit k σ2)
    have hdeg : ∀ σ1 ∈ (Finset.univ : Finset (Equiv.Perm (Fin 7))),
        ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (R σ1)).card ≤ symOrderSO3 k := by
      intro σ1 _
      have hsub : ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (R σ1)).image (fun σ2 => σ2 * σ1⁻¹) ⊆
          (Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (fun τ =>
            (∀ a b : Fin 7, pairCompat C.ndB a b (τ a) (τ b) = true) ∧
            tetSignCompat baseI
              (tetDet6Ivl (qBI (τ C.tetIdx.1)) (qBI (τ C.tetIdx.2.1))
                          (qBI (τ C.tetIdx.2.2.1)) (qBI (τ C.tetIdx.2.2.2))) = true) := by
        intro τ hτ
        rcases Finset.mem_image.mp hτ with ⟨σ2, hσ2, rfl⟩
        have hsimSO3 : AreLabeledSimilarSO3 (qOrbit k σ1) (qOrbit k σ2) := (Finset.mem_filter.mp hσ2).2
        have hsim : AreLabeledSimilarO3 (qOrbit k σ1) (qOrbit k σ2) := areLabeledSimilarO3_of_SO3 hsimSO3
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro a b
          have htot_inv : ∀ σ : Equiv.Perm (Fin 7),
              totalDistSq7 (qOrbit k σ) = totalDistSq7 (gauge14PosM (fun c => m (σ.symm c)) (uBranch k (fun c => m (σ.symm c)))) := by
            intro σ; unfold totalDistSq7 qOrbit
            exact Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => rfl
          have htot2 : 0 < totalDistSq7 (qOrbit k σ2) := by
            rw [htot_inv σ2]; exact (hbase k (fun c => m (σ2.symm c)) (hm_perm σ2)).2.2.2
          have hnd_eq := normDistPair_eq_of_labeledO3 hsim htot2 (σ1.symm a) (σ1.symm b)
          unfold normDistPair at hnd_eq
          rw [htot_inv σ1, htot_inv σ2] at hnd_eq
          simp only [qOrbit, Equiv.apply_symm_apply] at hnd_eq
          have hnd_val : normDistPair (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c)))) a b =
              normDistPair (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c)))) ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) b) := by
            simpa [normDistPair, Equiv.Perm.mul_apply] using hnd_eq
          unfold pairCompat
          cases h1 : pair21Idx a b with
          | none =>
            have hab : a = b := (pair21Idx_none_iff a b).mp h1
            subst hab
            have h2 : pair21Idx ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) a) = none := (pair21Idx_none_iff _ _).mpr rfl
            rw [h2]
          | some p1 =>
            have hab : a ≠ b := fun h => by rw [(pair21Idx_none_iff a b).mpr h] at h1; cases h1
            have hne2 : (σ2 * σ1⁻¹) a ≠ (σ2 * σ1⁻¹) b := fun h => hab ((σ2 * σ1⁻¹).injective h)
            cases h2 : pair21Idx ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) b) with
            | none => exact absurd ((pair21Idx_none_iff _ _).mp h2) hne2
            | some p2 =>
              have he1 : normDistPair (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c)))) a b =
                  normDistPair (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c)))) (pair21 p1).1 (pair21 p1).2 := by
                unfold normDistPair; rw [pair21Idx_some_distSq _ a b p1 h1]
              have he2 : normDistPair (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c)))) ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) b) =
                  normDistPair (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c)))) (pair21 p2).1 (pair21 p2).2 := by
                unfold normDistPair; rw [pair21Idx_some_distSq _ _ _ p2 h2]
              rw [he1, he2] at hnd_val
              unfold ndOverlap
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
              constructor
              · by_contra hgt
                have hlt : (C.ndB p2).hi < (C.ndB p1).lo := lt_of_not_ge hgt
                have hstrict := hdisj k p2 p1 hlt (fun c => m (σ2.symm c)) (fun c => m (σ1.symm c)) (hm_perm σ2) (hm_perm σ1)
                linarith
              · by_contra hgt
                have hlt : (C.ndB p1).hi < (C.ndB p2).lo := lt_of_not_ge hgt
                have hstrict := hdisj k p1 p2 hlt (fun c => m (σ1.symm c)) (fun c => m (σ2.symm c)) (hm_perm σ1) (hm_perm σ2)
                linarith
        · -- Orientation sign compatibility from `AreLabeledSimilarSO3`!
          by_contra hnot
          have hfalse : tetSignCompat baseI
              (tetDet6Ivl (qBI ((σ2 * σ1⁻¹) C.tetIdx.1)) (qBI ((σ2 * σ1⁻¹) C.tetIdx.2.1))
                          (qBI ((σ2 * σ1⁻¹) C.tetIdx.2.2.1)) (qBI ((σ2 * σ1⁻¹) C.tetIdx.2.2.2))) = false :=
            Bool.eq_false_iff.mpr hnot
          have hneg := hsign k (σ2 * σ1⁻¹) hfalse (fun c => m (σ2.symm c)) (fun c => m (σ1.symm c)) (hm_perm σ2) (hm_perm σ1)
          rcases hsimSO3 with ⟨s, hs, _, htet_eq⟩
          have ht := htet_eq (σ1.symm C.tetIdx.1) (σ1.symm C.tetIdx.2.1) (σ1.symm C.tetIdx.2.2.1) (σ1.symm C.tetIdx.2.2.2)
          simp only [qOrbit, Equiv.apply_symm_apply] at ht
          have ht' : tetDet6 (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c))) C.tetIdx.1)
                             (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c))) C.tetIdx.2.1)
                             (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c))) C.tetIdx.2.2.1)
                             (gauge14PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c))) C.tetIdx.2.2.2) =
              (Real.sqrt s) ^ 3 *
              tetDet6 (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c))) ((σ2 * σ1⁻¹) C.tetIdx.1))
                      (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c))) ((σ2 * σ1⁻¹) C.tetIdx.2.1))
                      (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c))) ((σ2 * σ1⁻¹) C.tetIdx.2.2.1))
                      (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c))) ((σ2 * σ1⁻¹) C.tetIdx.2.2.2)) := by
            simpa [Equiv.Perm.mul_apply] using ht
          rw [ht'] at hneg
          have hsq_nonneg : 0 ≤ (Real.sqrt s) ^ 3 *
              (tetDet6 (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c))) ((σ2 * σ1⁻¹) C.tetIdx.1))
                       (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c))) ((σ2 * σ1⁻¹) C.tetIdx.2.1))
                       (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c))) ((σ2 * σ1⁻¹) C.tetIdx.2.2.1))
                       (gauge14PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c))) ((σ2 * σ1⁻¹) C.tetIdx.2.2.2))) ^ 2 := by
            positivity
          nlinarith
      have hinj : Function.Injective (fun σ2 : Equiv.Perm (Fin 7) => σ2 * σ1⁻¹) :=
        mul_left_injective σ1⁻¹
      calc ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (R σ1)).card
          = (((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (R σ1)).image (fun σ2 => σ2 * σ1⁻¹)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (fun τ =>
              (∀ a b : Fin 7, pairCompat C.ndB a b (τ a) (τ b) = true) ∧
              tetSignCompat baseI
                (tetDet6Ivl (qBI (τ C.tetIdx.1)) (qBI (τ C.tetIdx.2.1))
                            (qBI (τ C.tetIdx.2.2.1)) (qBI (τ C.tetIdx.2.2.2))) = true)).card :=
            Finset.card_le_card hsub
        _ ≤ symOrderSO3 k := card_compat_SO3_le k
    rcases exists_independent_subset_of_deg_le R (fun σ => areLabeledSimilarSO3_refl _)
        (fun _ _ h => areLabeledSimilarSO3_symm h) (symOrderSO3 k) Finset.univ hdeg with
      ⟨S, _, hS_ind, hS_mul⟩
    have hcard_S7 : (Finset.univ : Finset (Equiv.Perm (Fin 7))).card = 5040 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    rw [hcard_S7] at hS_mul
    have hdiv : 5040 / symOrderSO3 k ≤ S.card :=
      Nat.div_le_of_le_mul (by rwa [mul_comm])
    exact ⟨S, hS_ind, hdiv⟩
  choose Sk hSk_ind hSk_card using hSk
  let allPairs : Finset ((k : Fin 20) × Equiv.Perm (Fin 7)) := Finset.univ.sigma Sk
  have hcard_ge : 40950 ≤ allPairs.card := by
    rw [Finset.card_sigma, ← sum_orbit_SO3]
    exact Finset.sum_le_sum fun k _ => hSk_card k
  let e := allPairs.equivFin
  let pick : Fin 40950 → (k : Fin 20) × Equiv.Perm (Fin 7) :=
    fun a => (e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩).val
  have hpick_mem : ∀ a : Fin 40950, pick a ∈ allPairs :=
    fun a => (e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩).property
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    have hsub : e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩ = e.symm ⟨b.val, lt_of_lt_of_le b.isLt hcard_ge⟩ :=
      Subtype.ext hab
    have hfin := e.symm.injective hsub
    have hval : a.val = b.val := congrArg (fun x : Fin allPairs.card => x.val) hfin
    exact Fin.ext hval
  refine ⟨fun a => qOrbit (pick a).1 (pick a).2, fun a => lamOrbit (pick a).1 (pick a).2, ?_, ?_, ?_⟩
  · intro a
    exact isNewtonian7CC_comp_perm (pick a).2 (hbase (pick a).1 _ (hm_perm (pick a).2)).1
  · intro a
    exact strictly3D7_comp_perm (pick a).2 (hbase (pick a).1 _ (hm_perm (pick a).2)).2.1
  · intro a b hne hsimSO3
    have hpne : pick a ≠ pick b := fun h => hne (hpick_inj h)
    by_cases hk : (pick a).1 = (pick b).1
    · change AreLabeledSimilarSO3 (qOrbit (pick a).1 (pick a).2) (qOrbit (pick b).1 (pick b).2) at hsimSO3
      rcases pa : pick a with ⟨k1, σ1⟩
      rcases pb : pick b with ⟨k2, σ2⟩
      rw [pa, pb] at hk hsimSO3 hpne
      dsimp only at hk; subst hk
      have hσne : σ1 ≠ σ2 := fun h => hpne (by subst h; rfl)
      have h1 : σ1 ∈ Sk k1 := (Finset.mem_sigma.mp (pa ▸ hpick_mem a)).2
      have h2 : σ2 ∈ Sk k1 := (Finset.mem_sigma.mp (pb ▸ hpick_mem b)).2
      exact hSk_ind k1 σ1 h1 σ2 h2 hσne hsimSO3
    · rcases areLabeledSimilarO3_of_SO3 hsimSO3 with ⟨s, hs, hd⟩
      have hsim7 : AreSimilar7
          (gauge14PosM (fun c => m ((pick a).2.symm c)) (uBranch (pick a).1 (fun c => m ((pick a).2.symm c))))
          (gauge14PosM (fun c => m ((pick b).2.symm c)) (uBranch (pick b).1 (fun c => m ((pick b).2.symm c)))) := by
        refine ⟨s, (pick a).2 * (pick b).2⁻¹, hs, fun i j => ?_⟩
        have h := hd ((pick b).2.symm i) ((pick b).2.symm j)
        simpa [qOrbit, Equiv.Perm.mul_apply] using h
      exact hsep (pick a).1 (pick b).1 hk _ _ (hm_perm (pick a).2) (hm_perm (pick b).2) hsim7

end Spatial7
