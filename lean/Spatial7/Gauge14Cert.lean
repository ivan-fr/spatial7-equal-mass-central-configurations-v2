import Spatial7.BanachEngine

/-!
# Sound Rational Interval Arithmetic (`QIvl`), 14-DOF Full-3D Jacobian Engine, and `AreSimilar7` Cut Witnesses

Provides:
1. `QIvl`: sound rational interval arithmetic with containment check `subIvl` (preventing
   denominator blowup during 14×14 matrix multiplication in the Lean 4 kernel).
2. `gauge14Jac` & `gauge14_hasDerivAt_seg`: exact analytical 14×14 Jacobian of the full-3D
   equal-mass map `gauge14F` and its directional derivative along any collision-free segment.
3. `Gauge14Cert` & `certify_gauge14_root`: single reusable theorem converting a finite rational
   certificate (`C.valid = true`, checked purely by `decide +kernel` with zero `native_decide`)
   into an exact root `ustar ∈ closedBox C.x0 C.δ` satisfying:
   - ALL 21 Cartesian Newtonian equations (`IsNewtonian7CC`),
   - strict 3D non-coplanarity (`Strictly3D7`),
   - full 14-dimensional Jacobian nondegeneracy (`∀ v, J(ustar) v = 0 → v = 0`),
   - certified normalized 21-squared-distance spectrum bounds (`C.ndB`).
4. `not_areSimilar7_of_cut`: exact rational cut-witness theorem proving `¬ AreSimilar7`
   modulo ALL uniform scalings `s > 0`, `O(3)` rotations/reflections, translations, and
   arbitrary `S_7` body relabelings!
-/

open scoped BigOperators
open Set

namespace Spatial7

/-! ## Section 1: Sound Rational Interval Arithmetic (`QIvl`) -/

structure QIvl where
  lo : ℚ
  hi : ℚ

def QIvl.Mem (x : ℝ) (I : QIvl) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def QIvl.const (q : ℚ) : QIvl := ⟨q, q⟩
def QIvl.add (a b : QIvl) : QIvl := ⟨a.lo + b.lo, a.hi + b.hi⟩
def QIvl.sub (a b : QIvl) : QIvl := ⟨a.lo - b.hi, a.hi - b.lo⟩
def QIvl.neg (a : QIvl) : QIvl := ⟨-a.hi, -a.lo⟩

def QIvl.mul (a b : QIvl) : QIvl :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def QIvl.scale (c : ℚ) (a : QIvl) : QIvl :=
  if 0 ≤ c then ⟨c * a.lo, c * a.hi⟩ else ⟨c * a.hi, c * a.lo⟩

def QIvl.sq (a : QIvl) : QIvl :=
  let lo' := if 0 ≤ a.lo then a.lo * a.lo else if a.hi ≤ 0 then a.hi * a.hi else 0
  ⟨lo', max (a.lo * a.lo) (a.hi * a.hi)⟩

def QIvl.dInvCubeOf (rI icI : QIvl) : QIvl :=
  ⟨-(3 / 2) * icI.hi / rI.lo, -(3 / 2) * icI.lo / rI.hi⟩

def QIvl.absMax (I : QIvl) : ℚ :=
  max (-I.lo) I.hi

def QIvl.subIvl (a b : QIvl) : Bool :=
  decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)

def QIvl.sumFin {n : ℕ} (f : Fin n → QIvl) : QIvl :=
  ⟨∑ i : Fin n, (f i).lo, ∑ i : Fin n, (f i).hi⟩

lemma QIvl.mem_const (q : ℚ) : QIvl.Mem (q : ℝ) (QIvl.const q) :=
  ⟨le_rfl, le_rfl⟩

lemma QIvl.Mem.congr {x y : ℝ} {I : QIvl} (hx : I.Mem x) (heq : x = y) : I.Mem y :=
  heq ▸ hx

lemma QIvl.Mem.of_subIvl {x : ℝ} {a b : QIvl} (hx : a.Mem x) (hsub : a.subIvl b = true) :
    b.Mem x := by
  unfold QIvl.subIvl at hsub
  rcases Bool.and_eq_true_iff.mp hsub with ⟨h1, h2⟩
  have hlo : (b.lo : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast of_decide_eq_true h1
  have hhi : (a.hi : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast of_decide_eq_true h2
  exact ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩

lemma QIvl.Mem.mem_add {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x + y) := by
  simp only [QIvl.Mem, QIvl.add, Rat.cast_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QIvl.Mem.mem_sub {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x - y) := by
  simp only [QIvl.Mem, QIvl.sub, Rat.cast_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QIvl.Mem.mem_neg {x : ℝ} {a : QIvl} (hx : a.Mem x) :
    a.neg.Mem (-x) := by
  simp only [QIvl.Mem, QIvl.neg, Rat.cast_neg]; constructor <;> linarith [hx.1, hx.2]

lemma QIvl.Mem.mem_scale {x : ℝ} {a : QIvl} (hx : a.Mem x) (c : ℚ) :
    (a.scale c).Mem ((c : ℝ) * x) := by
  unfold QIvl.scale QIvl.Mem
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [Rat.cast_mul]; constructor <;> nlinarith [hx.1, hx.2]
  · have hcR : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := le_of_not_ge hc
      exact_mod_cast this
    simp only [Rat.cast_mul]; constructor <;> nlinarith [hx.1, hx.2]

lemma QIvl.Mem.mem_mul {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x * y) := by
  unfold QIvl.mul QIvl.Mem
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  constructor
  · by_cases hy0 : 0 ≤ y
    · have hlo : (a.lo : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans (min_le_of_left_le (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) hlo)
      · exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)) hlo)
    · have hlo : (a.hi : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) hlo)
      · exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)) hlo)
  · by_cases hy0 : 0 ≤ y
    · have hhi : x * y ≤ (a.hi : ℝ) * y := mul_le_mul_of_nonneg_right hx2 hy0
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonneg_left hy2 ha0)) (le_max_of_le_right (le_max_right _ _))
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0))) (le_max_of_le_right (le_max_left _ _))
    · have hhi : x * y ≤ (a.lo : ℝ) * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonneg_left hy2 ha0)) (le_max_of_le_left (le_max_right _ _))
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0))) (le_max_of_le_left (le_max_left _ _))

lemma QIvl.Mem.mem_sq {x : ℝ} {a : QIvl} (hx : a.Mem x) :
    a.sq.Mem (x ^ 2) := by
  unfold QIvl.sq QIvl.Mem
  have hx1 := hx.1; have hx2 := hx.2
  constructor
  · split_ifs with h1 h2
    · have h1R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
      simp only [Rat.cast_mul]; nlinarith
    · have h2R : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h2
      simp only [Rat.cast_mul]; nlinarith
    · simp only [Rat.cast_zero]; exact sq_nonneg x
  · simp only [Rat.cast_max, Rat.cast_mul]
    by_cases hx0 : 0 ≤ x
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)

lemma QIvl.mem_sumFin {n : ℕ} {fR : Fin n → ℝ} {fI : Fin n → QIvl}
    (hf : ∀ i : Fin n, (fI i).Mem (fR i)) :
    (QIvl.sumFin fI).Mem (∑ i : Fin n, fR i) := by
  unfold QIvl.sumFin QIvl.Mem
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (hf i).1, Finset.sum_le_sum fun i _ => (hf i).2⟩

lemma QIvl.mem_invCube {r2 : ℝ} {rI icI : QIvl} (hr : rI.Mem r2)
    (hr_pos : 0 < rI.lo) (hic_pos : 0 < icI.lo) (hic_hi_pos : 0 < icI.hi)
    (hlo : icI.lo ^ 2 * rI.hi ^ 3 ≤ 1) (hhi : 1 ≤ icI.hi ^ 2 * rI.lo ^ 3) :
    icI.Mem (invCube r2) := by
  have hr_loR : (0 : ℝ) < (rI.lo : ℝ) := by exact_mod_cast hr_pos
  have hr2_pos : 0 < r2 := lt_of_lt_of_le hr_loR hr.1
  have hic_loR : (0 : ℝ) < (icI.lo : ℝ) := by exact_mod_cast hic_pos
  have hic_hiR : (0 : ℝ) < (icI.hi : ℝ) := by exact_mod_cast hic_hi_pos
  have hloR : (icI.lo : ℝ) ^ 2 * (rI.hi : ℝ) ^ 3 ≤ 1 := by exact_mod_cast hlo
  have hhiR : 1 ≤ (icI.hi : ℝ) ^ 2 * (rI.lo : ℝ) ^ 3 := by exact_mod_cast hhi
  exact ⟨invCube_lower hr2_pos hr.2 hic_loR hloR, invCube_upper hr_loR hr.1 hic_hiR hhiR⟩

lemma QIvl.mem_dInvCube {r2 : ℝ} {rI icI : QIvl} (hr : rI.Mem r2) (hic : icI.Mem (invCube r2))
    (hr_pos : 0 < rI.lo) (hic_pos : 0 < icI.lo) :
    (QIvl.dInvCubeOf rI icI).Mem (dInvCube r2) := by
  have hr_loR : (0 : ℝ) < (rI.lo : ℝ) := by exact_mod_cast hr_pos
  have hic_loR : (0 : ℝ) < (icI.lo : ℝ) := by exact_mod_cast hic_pos
  have hb := dInvCube_bounds hr_loR hr.1 hr.2 hic_loR hic.1 hic.2
  unfold QIvl.dInvCubeOf QIvl.Mem
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat]
  simpa [neg_div] using hb

lemma QIvl.abs_le_absMax {x : ℝ} {I : QIvl} (hx : I.Mem x) :
    |x| ≤ (I.absMax : ℝ) := by
  unfold QIvl.absMax
  simp only [Rat.cast_max, Rat.cast_neg]
  rw [abs_le]
  exact ⟨by have : -((I.lo : ℝ)) ≤ max (-(I.lo : ℝ)) (I.hi : ℝ) := le_max_left _ _; linarith [hx.1],
         le_trans hx.2 (le_max_right _ _)⟩

lemma QIvl.ne_zero_of_pos_or_neg {x : ℝ} {I : QIvl} (hx : I.Mem x)
    (h : decide (0 < I.lo) || decide (I.hi < 0) = true) : x ≠ 0 := by
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · have hlo : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast of_decide_eq_true h1
    linarith [hx.1]
  · have hhi : (I.hi : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h2
    linarith [hx.2]

/-! ## Section 2: Affine Coordinate Coefficients & Exact 14×14 Analytical Jacobian `gauge14Jac` -/

/-- Exact linear sensitivity `∂(gauge14Pos u i d) / ∂(u k) ∈ {-1, 0, 1}`. -/
def posCoeff (i : Fin 7) (d : Fin 3) (k : Fin 14) : ℚ :=
  if i = 0 then 0
  else if i = 6 then (if (gauge14Var k).2 = d then -1 else 0)
  else if gauge14Var k = (i, d) then 1 else 0

/-- Constant offset of `gauge14Pos u i d`. -/
def posConst (i : Fin 7) (d : Fin 3) : ℚ :=
  if d = 0 then (if i = 0 then 1 else if i = 6 then -1 else 0) else 0

lemma gauge14Pos_eq_affine (u : Fin 14 → ℝ) (i : Fin 7) (d : Fin 3) :
    gauge14Pos u i d = (posConst i d : ℝ) + ∑ k : Fin 14, (posCoeff i d k : ℝ) * u k := by
  fin_cases i <;> fin_cases d <;>
    simp [gauge14Pos, vec3, posConst, posCoeff, gauge14Var, Fin.sum_univ_succ] <;> ring

/-- Exact sensitivity of the coordinate difference `(q i d - q j d)` with respect to `u k`. -/
def diffCoeff (i j : Fin 7) (d : Fin 3) (k : Fin 14) : ℚ :=
  posCoeff i d k - posCoeff j d k

/-- Exact derivative of `force7 (gauge14Pos u) i d` with respect to `u k`. -/
noncomputable def dForce7 (q : Fin 7 → Fin 3 → ℝ) (i : Fin 7) (d : Fin 3) (k : Fin 14) : ℝ :=
  ∑ j : Fin 7, if j = i then 0 else
    (diffCoeff i j d k : ℝ) * invCube (distSq (q i) (q j))
    + (q i d - q j d) * dInvCube (distSq (q i) (q j)) *
        (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ))

/-- Exact 14×14 analytical Jacobian `∂(gauge14F u r) / ∂(u k)`. -/
noncomputable def gauge14Jac (u : Fin 14 → ℝ) (r k : Fin 14) : ℝ :=
  let q := gauge14Pos u
  let bd := gauge14Var r
  dForce7 q bd.1 bd.2 k - dForce7 q 0 0 k * q bd.1 bd.2 - gauge14Lam u * (posCoeff bd.1 bd.2 k : ℝ)

lemma hasDerivAt_gauge14Pos_seg (x y : Fin 14 → ℝ) (t : ℝ) (i : Fin 7) (d : Fin 3) :
    HasDerivAt (fun s => gauge14Pos (fun l => x l + s * (y l - x l)) i d)
      (∑ k : Fin 14, (posCoeff i d k : ℝ) * (y k - x k)) t := by
  have hfun : (fun s => gauge14Pos (fun l => x l + s * (y l - x l)) i d) =
      fun s => (posConst i d : ℝ) + ∑ k : Fin 14, (posCoeff i d k : ℝ) * (x k + s * (y k - x k)) := by
    ext s; exact gauge14Pos_eq_affine _ i d
  rw [hfun]
  have hsum : HasDerivAt (fun s => ∑ k : Fin 14, (posCoeff i d k : ℝ) * (x k + s * (y k - x k)))
      (∑ k : Fin 14, (posCoeff i d k : ℝ) * (y k - x k)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hl : HasDerivAt (fun s : ℝ => x k + s * (y k - x k)) (y k - x k) t := by
      simpa using ((hasDerivAt_id t).mul_const (y k - x k)).const_add (x k)
    exact hl.const_mul (posCoeff i d k : ℝ)
  exact hsum.const_add (posConst i d : ℝ)

lemma hasDerivAt_gauge14Diff_seg (x y : Fin 14 → ℝ) (t : ℝ) (i j : Fin 7) (d : Fin 3) :
    HasDerivAt (fun s => gauge14Pos (fun l => x l + s * (y l - x l)) i d -
                         gauge14Pos (fun l => x l + s * (y l - x l)) j d)
      (∑ k : Fin 14, (diffCoeff i j d k : ℝ) * (y k - x k)) t := by
  have hsub := (hasDerivAt_gauge14Pos_seg x y t i d).sub (hasDerivAt_gauge14Pos_seg x y t j d)
  refine hsub.congr_deriv ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by unfold diffCoeff; push_cast; ring

lemma hasDerivAt_gauge14DistSq_seg (x y : Fin 14 → ℝ) (t : ℝ) (i j : Fin 7) :
    let u := fun l => x l + t * (y l - x l)
    let q := gauge14Pos u
    HasDerivAt (fun s => distSq (gauge14Pos (fun l => x l + s * (y l - x l)) i)
                                (gauge14Pos (fun l => x l + s * (y l - x l)) j))
      (∑ k : Fin 14, (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) * (y k - x k)) t := by
  intro u q
  unfold distSq
  have hsum : HasDerivAt (fun s => ∑ c : Fin 3,
      (gauge14Pos (fun l => x l + s * (y l - x l)) i c -
       gauge14Pos (fun l => x l + s * (y l - x l)) j c) ^ 2)
      (∑ c : Fin 3, 2 * (q i c - q j c) * ∑ k : Fin 14, (diffCoeff i j c k : ℝ) * (y k - x k)) t := by
    refine HasDerivAt.fun_sum fun c _ => ?_
    have hd := (hasDerivAt_gauge14Diff_seg x y t i j c).pow 2
    refine hd.congr_deriv ?_; dsimp only [q, u]; ring
  refine hsum.congr_deriv ?_
  have hrew : ∀ c : Fin 3, 2 * (q i c - q j c) * (∑ k : Fin 14, (diffCoeff i j c k : ℝ) * (y k - x k)) =
      ∑ k : Fin 14, (2 * ((q i c - q j c) * (diffCoeff i j c k : ℝ))) * (y k - x k) := by
    intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

lemma hasDerivAt_force7_seg (x y : Fin 14 → ℝ) (t : ℝ)
    (hcf : ∀ i j : Fin 7, i ≠ j →
      0 < distSq (gauge14Pos (fun l => x l + t * (y l - x l)) i)
                 (gauge14Pos (fun l => x l + t * (y l - x l)) j))
    (i : Fin 7) (d : Fin 3) :
    HasDerivAt (fun s => force7 (gauge14Pos (fun l => x l + s * (y l - x l))) i d)
      (∑ k : Fin 14, dForce7 (gauge14Pos (fun l => x l + t * (y l - x l))) i d k * (y k - x k)) t := by
  let u := fun l => x l + t * (y l - x l)
  let q := gauge14Pos u
  unfold force7
  have hsum : HasDerivAt (fun s => ∑ j : Fin 7, if j = i then (0 : ℝ) else
      (gauge14Pos (fun l => x l + s * (y l - x l)) i d -
       gauge14Pos (fun l => x l + s * (y l - x l)) j d) *
      invCube (distSq (gauge14Pos (fun l => x l + s * (y l - x l)) i)
                      (gauge14Pos (fun l => x l + s * (y l - x l)) j)))
      (∑ j : Fin 7, if j = i then (0 : ℝ) else
        (∑ k : Fin 14, (diffCoeff i j d k : ℝ) * (y k - x k)) * invCube (distSq (q i) (q j)) +
        (q i d - q j d) * (dInvCube (distSq (q i) (q j)) *
          ∑ k : Fin 14, (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) * (y k - x k))) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; exact hasDerivAt_const t (0 : ℝ)
    · simp only [hji, ↓reduceIte]
      have hdiff := hasDerivAt_gauge14Diff_seg x y t i j d
      have hr2 : HasDerivAt (fun s => distSq (gauge14Pos (fun l => x l + s * (y l - x l)) i)
                                             (gauge14Pos (fun l => x l + s * (y l - x l)) j))
          (∑ k : Fin 14, (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) * (y k - x k)) t :=
        hasDerivAt_gauge14DistSq_seg x y t i j
      have hic : HasDerivAt (fun s => invCube (distSq (gauge14Pos (fun l => x l + s * (y l - x l)) i)
                                                      (gauge14Pos (fun l => x l + s * (y l - x l)) j)))
          (dInvCube (distSq (q i) (q j)) *
            ∑ k : Fin 14, (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) * (y k - x k)) t :=
        HasDerivAt.comp t (hasDerivAt_invCube_alt (hcf i j (Ne.symm hji))) hr2
      exact hdiff.mul hic
  refine hsum.congr_deriv ?_
  unfold dForce7
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [q, u]; ring

/-- Exact 1D directional derivative of `gauge14F` along any collision-free segment in `ℝ^14`. -/
theorem gauge14_hasDerivAt_seg (x y : Fin 14 → ℝ) (t : ℝ)
    (hcf : ∀ i j : Fin 7, i ≠ j →
      0 < distSq (gauge14Pos (fun l => x l + t * (y l - x l)) i)
                 (gauge14Pos (fun l => x l + t * (y l - x l)) j))
    (r : Fin 14) :
    HasDerivAt (fun s => gauge14F (fun l => x l + s * (y l - x l)) r)
      (∑ k : Fin 14, gauge14Jac (fun l => x l + t * (y l - x l)) r k * (y k - x k)) t := by
  let u := fun l => x l + t * (y l - x l)
  let bd := gauge14Var r
  have hf := hasDerivAt_force7_seg x y t hcf bd.1 bd.2
  have hlam := hasDerivAt_force7_seg x y t hcf 0 0
  have hpos := hasDerivAt_gauge14Pos_seg x y t bd.1 bd.2
  have htot := hf.sub (hlam.mul hpos)
  refine htot.congr_deriv ?_
  unfold gauge14Jac gauge14Lam
  simp only [bd, u]
  have h1 : (∑ k : Fin 14, dForce7 (gauge14Pos u) bd.1 bd.2 k * (y k - x k)) -
      ((∑ k : Fin 14, dForce7 (gauge14Pos u) 0 0 k * (y k - x k)) * gauge14Pos u bd.1 bd.2 +
       force7 (gauge14Pos u) 0 0 * ∑ k : Fin 14, (posCoeff bd.1 bd.2 k : ℝ) * (y k - x k)) =
      ∑ k : Fin 14, (dForce7 (gauge14Pos u) bd.1 bd.2 k -
        dForce7 (gauge14Pos u) 0 0 k * gauge14Pos u bd.1 bd.2 -
        force7 (gauge14Pos u) 0 0 * (posCoeff bd.1 bd.2 k : ℝ)) * (y k - x k) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact h1

/-! ## Section 3: Computable Rational Interval Evaluators for All 21 Distances, `gauge14F`, and `gauge14Jac` -/

/-- Canonical list of the 21 unordered pairs `(i, j)` with `i < j` among 7 bodies. -/
def pair21 : Fin 21 → Fin 7 × Fin 7 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 5), (2, 6),
    (3, 4), (3, 5), (3, 6),
    (4, 5), (4, 6),
    (5, 6)]

/-- Symmetric index lookup `Fin 7 → Fin 7 → Option (Fin 21)` (`none` on diagonal). -/
def pair21Idx : Fin 7 → Fin 7 → Option (Fin 21)
  | 0, 1 | 1, 0 => some 0
  | 0, 2 | 2, 0 => some 1
  | 0, 3 | 3, 0 => some 2
  | 0, 4 | 4, 0 => some 3
  | 0, 5 | 5, 0 => some 4
  | 0, 6 | 6, 0 => some 5
  | 1, 2 | 2, 1 => some 6
  | 1, 3 | 3, 1 => some 7
  | 1, 4 | 4, 1 => some 8
  | 1, 5 | 5, 1 => some 9
  | 1, 6 | 6, 1 => some 10
  | 2, 3 | 3, 2 => some 11
  | 2, 4 | 4, 2 => some 12
  | 2, 5 | 5, 2 => some 13
  | 2, 6 | 6, 2 => some 14
  | 3, 4 | 4, 3 => some 15
  | 3, 5 | 5, 3 => some 16
  | 3, 6 | 6, 3 => some 17
  | 4, 5 | 5, 4 => some 18
  | 4, 6 | 6, 4 => some 19
  | 5, 6 | 6, 5 => some 20
  | _, _ => none

lemma pair21Idx_none_iff (i j : Fin 7) : pair21Idx i j = none ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma pair21Idx_some_eq : ∀ (i j : Fin 7) (p : Fin 21), pair21Idx i j = some p →
    (i = (pair21 p).1 ∧ j = (pair21 p).2) ∨ (i = (pair21 p).2 ∧ j = (pair21 p).1) := by
  decide

lemma pair21Idx_some_distSq (q : Fin 7 → Fin 3 → ℝ) (i j : Fin 7) (p : Fin 21)
    (h : pair21Idx i j = some p) :
    distSq (q i) (q j) = distSq (q (pair21 p).1) (q (pair21 p).2) := by
  rcases pair21Idx_some_eq i j p h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact distSq_symm _ _

/-- Interval positions of all 7 bodies from 14 coordinate intervals `uI : Fin 14 → QIvl`. -/
def gauge14PosIvl (uI : Fin 14 → QIvl) : Fin 7 → Fin 3 → QIvl
  | 0, 0 => QIvl.const 1
  | 0, 1 => QIvl.const 0
  | 0, 2 => QIvl.const 0
  | 1, 0 => uI 0
  | 1, 1 => uI 1
  | 1, 2 => QIvl.const 0
  | 2, 0 => uI 2
  | 2, 1 => uI 3
  | 2, 2 => uI 4
  | 3, 0 => uI 5
  | 3, 1 => uI 6
  | 3, 2 => uI 7
  | 4, 0 => uI 8
  | 4, 1 => uI 9
  | 4, 2 => uI 10
  | 5, 0 => uI 11
  | 5, 1 => uI 12
  | 5, 2 => uI 13
  | 6, 0 => ((((QIvl.const 1).add (uI 0)).add (uI 2)).add (((uI 5).add (uI 8)).add (uI 11))).neg
  | 6, 1 => ((((uI 1).add (uI 3)).add (uI 6)).add ((uI 9).add (uI 12))).neg
  | 6, 2 => (((uI 4).add (uI 7)).add ((uI 10).add (uI 13))).neg

lemma gauge14PosIvl_sound {u : Fin 14 → ℝ} {uI : Fin 14 → QIvl}
    (hu : ∀ k : Fin 14, (uI k).Mem (u k)) (i : Fin 7) (d : Fin 3) :
    (gauge14PosIvl uI i d).Mem (gauge14Pos u i d) := by
  fin_cases i <;> fin_cases d
  · exact (QIvl.mem_const 1).congr (by simp [gauge14Pos, vec3])
  · exact (QIvl.mem_const 0).congr (by simp [gauge14Pos, vec3])
  · exact (QIvl.mem_const 0).congr (by simp [gauge14Pos, vec3])
  · exact hu 0
  · exact hu 1
  · exact (QIvl.mem_const 0).congr (by simp [gauge14Pos, vec3])
  · exact hu 2
  · exact hu 3
  · exact hu 4
  · exact hu 5
  · exact hu 6
  · exact hu 7
  · exact hu 8
  · exact hu 9
  · exact hu 10
  · exact hu 11
  · exact hu 12
  · exact hu 13
  · exact (((((QIvl.mem_const 1).mem_add (hu 0)).mem_add (hu 2)).mem_add
      (((hu 5).mem_add (hu 8)).mem_add (hu 11))).mem_neg).congr (by simp [gauge14Pos, vec3]; ring)
  · exact (((((hu 1).mem_add (hu 3)).mem_add (hu 6)).mem_add
      ((hu 9).mem_add (hu 12))).mem_neg).congr (by simp [gauge14Pos, vec3]; ring)
  · exact ((((hu 4).mem_add (hu 7)).mem_add
      ((hu 10).mem_add (hu 13))).mem_neg).congr (by simp [gauge14Pos, vec3]; ring)

/-- Interval squared distance for pair `(i, j)`. -/
def distSqIvl (qI : Fin 7 → Fin 3 → QIvl) (i j : Fin 7) : QIvl :=
  (((qI i 0).sub (qI j 0)).sq.add ((qI i 1).sub (qI j 1)).sq).add ((qI i 2).sub (qI j 2)).sq

lemma distSqIvl_sound {q : Fin 7 → Fin 3 → ℝ} {qI : Fin 7 → Fin 3 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d)) (i j : Fin 7) :
    (distSqIvl qI i j).Mem (distSq (q i) (q j)) := by
  have h := (((hq i 0).mem_sub (hq j 0)).mem_sq.mem_add
    ((hq i 1).mem_sub (hq j 1)).mem_sq).mem_add ((hq i 2).mem_sub (hq j 2)).mem_sq
  exact h.congr (by unfold distSq; rw [Fin.sum_univ_three])

def dist21Ivls (qI : Fin 7 → Fin 3 → QIvl) (p : Fin 21) : QIvl :=
  distSqIvl qI (pair21 p).1 (pair21 p).2

/-- Lookup `ic` for `(i, j)` (returns `const 0` on diagonal). -/
def lookup21 (arr : Fin 21 → QIvl) (i j : Fin 7) : QIvl :=
  match pair21Idx i j with
  | none => QIvl.const 0
  | some p => arr p

/-- Sound interval enclosure for `force7 q i d`. -/
def force7Ivl (qI : Fin 7 → Fin 3 → QIvl) (ic : Fin 21 → QIvl) (i : Fin 7) (d : Fin 3) : QIvl :=
  QIvl.sumFin fun j : Fin 7 =>
    if j = i then QIvl.const 0
    else ((qI i d).sub (qI j d)).mul (lookup21 ic i j)

lemma force7Ivl_sound {q : Fin 7 → Fin 3 → ℝ} {qI : Fin 7 → Fin 3 → QIvl} {ic : Fin 21 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d))
    (hic : ∀ p : Fin 21, (ic p).Mem (invCube (distSq (q (pair21 p).1) (q (pair21 p).2))))
    (i : Fin 7) (d : Fin 3) :
    (force7Ivl qI ic i d).Mem (force7 q i d) := by
  unfold force7Ivl force7
  refine QIvl.mem_sumFin fun j => ?_
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; simpa using QIvl.mem_const 0
  · simp only [hji, ↓reduceIte]
    have hne : pair21Idx i j ≠ none := by intro h; exact hji ((pair21Idx_none_iff i j).mp h).symm
    cases hidx : pair21Idx i j with
    | none => exact absurd hidx hne
    | some p =>
      have hd := pair21Idx_some_distSq q i j p hidx
      have hic_ij : (lookup21 ic i j).Mem (invCube (distSq (q i) (q j))) := by
        unfold lookup21; rw [hidx, hd]; exact hic p
      exact ((hq i d).mem_sub (hq j d)).mem_mul hic_ij

/-- Sound interval enclosure for `gauge14F u r`. -/
def gauge14FIvl (qI : Fin 7 → Fin 3 → QIvl) (ic : Fin 21 → QIvl) (lamI : QIvl) (r : Fin 14) : QIvl :=
  let bd := gauge14Var r
  (force7Ivl qI ic bd.1 bd.2).sub (lamI.mul (qI bd.1 bd.2))

/-- Fast sound interval enclosure for `dForce7 q i d k` (skips all zero-sensitivity pairs!). -/
def dForce7Ivl (qI : Fin 7 → Fin 3 → QIvl) (ic dic : Fin 21 → QIvl)
    (i : Fin 7) (d : Fin 3) (k : Fin 14) : QIvl :=
  QIvl.sumFin fun j : Fin 7 =>
    if j = i then QIvl.const 0
    else
      let c0 := diffCoeff i j 0 k
      let c1 := diffCoeff i j 1 k
      let c2 := diffCoeff i j 2 k
      if c0 = 0 ∧ c1 = 0 ∧ c2 = 0 then QIvl.const 0
      else
        let cd := diffCoeff i j d k
        let t1 := if cd = 0 then QIvl.const 0 else (lookup21 ic i j).scale cd
        let s0 := if c0 = 0 then QIvl.const 0 else ((qI i 0).sub (qI j 0)).scale (2 * c0)
        let s1 := if c1 = 0 then QIvl.const 0 else ((qI i 1).sub (qI j 1)).scale (2 * c1)
        let s2 := if c2 = 0 then QIvl.const 0 else ((qI i 2).sub (qI j 2)).scale (2 * c2)
        let dr2 := (s0.add s1).add s2
        let t2 := (((qI i d).sub (qI j d)).mul (lookup21 dic i j)).mul dr2
        t1.add t2

private lemma scale_if_zero_mem {x : ℝ} {I : QIvl} (hx : I.Mem x) (c : ℚ) :
    (if c = 0 then QIvl.const 0 else I.scale c).Mem ((c : ℝ) * x) := by
  by_cases hc : c = 0
  · subst hc; simp only [↓reduceIte, Rat.cast_zero, zero_mul]; simpa using QIvl.mem_const 0
  · simp only [hc, ↓reduceIte]; exact hx.mem_scale c

lemma dForce7Ivl_sound {q : Fin 7 → Fin 3 → ℝ} {qI : Fin 7 → Fin 3 → QIvl}
    {ic dic : Fin 21 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d))
    (hic : ∀ p : Fin 21, (ic p).Mem (invCube (distSq (q (pair21 p).1) (q (pair21 p).2))))
    (hdic : ∀ p : Fin 21, (dic p).Mem (dInvCube (distSq (q (pair21 p).1) (q (pair21 p).2))))
    (i : Fin 7) (d : Fin 3) (k : Fin 14) :
    (dForce7Ivl qI ic dic i d k).Mem (dForce7 q i d k) := by
  unfold dForce7Ivl dForce7
  refine QIvl.mem_sumFin fun j => ?_
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; simpa using QIvl.mem_const 0
  · simp only [hji, ↓reduceIte]
    by_cases hall : diffCoeff i j 0 k = 0 ∧ diffCoeff i j 1 k = 0 ∧ diffCoeff i j 2 k = 0
    · simp only [hall, ↓reduceIte]
      rcases hall with ⟨hc0, hc1, hc2⟩
      have hcd : diffCoeff i j d k = 0 := by fin_cases d; exact hc0; exact hc1; exact hc2
      have hval : (diffCoeff i j d k : ℝ) * invCube (distSq (q i) (q j)) +
          (q i d - q j d) * dInvCube (distSq (q i) (q j)) *
            (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) = 0 := by
        rw [Fin.sum_univ_three, hcd, hc0, hc1, hc2]; simp
      rw [hval]; simpa using QIvl.mem_const 0
    · simp only [hall, ↓reduceIte]
      have hne : pair21Idx i j ≠ none := by intro h; exact hji ((pair21Idx_none_iff i j).mp h).symm
      cases hidx : pair21Idx i j with
      | none => exact absurd hidx hne
      | some p =>
        have hd := pair21Idx_some_distSq q i j p hidx
        have hic_ij : (lookup21 ic i j).Mem (invCube (distSq (q i) (q j))) := by
          unfold lookup21; rw [hidx, hd]; exact hic p
        have hdic_ij : (lookup21 dic i j).Mem (dInvCube (distSq (q i) (q j))) := by
          unfold lookup21; rw [hidx, hd]; exact hdic p
        have ht1 := scale_if_zero_mem hic_ij (diffCoeff i j d k)
        have hsc : ∀ c : Fin 3,
            (if diffCoeff i j c k = 0 then QIvl.const 0
             else ((qI i c).sub (qI j c)).scale (2 * diffCoeff i j c k)).Mem
            (2 * ((q i c - q j c) * (diffCoeff i j c k : ℝ))) := by
          intro c
          by_cases hc : diffCoeff i j c k = 0
          · simp only [hc, ↓reduceIte, Rat.cast_zero, mul_zero]; simpa using QIvl.mem_const 0
          · simp only [hc, ↓reduceIte]
            exact (((hq i c).mem_sub (hq j c)).mem_scale (2 * diffCoeff i j c k)).congr (by push_cast; ring)
        have hdr2 : ((((if diffCoeff i j 0 k = 0 then QIvl.const 0
              else ((qI i 0).sub (qI j 0)).scale (2 * diffCoeff i j 0 k)).add
            (if diffCoeff i j 1 k = 0 then QIvl.const 0
              else ((qI i 1).sub (qI j 1)).scale (2 * diffCoeff i j 1 k))).add
            (if diffCoeff i j 2 k = 0 then QIvl.const 0
              else ((qI i 2).sub (qI j 2)).scale (2 * diffCoeff i j 2 k)))).Mem
            (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) :=
          (((hsc 0).mem_add (hsc 1)).mem_add (hsc 2)).congr (by rw [Fin.sum_univ_three]; ring)
        have ht2 := (((hq i d).mem_sub (hq j d)).mem_mul hdic_ij).mem_mul hdr2
        exact ht1.mem_add ht2

/-- Sound interval enclosure for `gauge14Jac u r k` (taking precomputed `lamI` and `dLamI`). -/
def gauge14JacIvl (qI : Fin 7 → Fin 3 → QIvl) (ic dic : Fin 21 → QIvl)
    (lamI : QIvl) (dLamI : Fin 14 → QIvl) (r k : Fin 14) : QIvl :=
  let bd := gauge14Var r
  let pc := posCoeff bd.1 bd.2 k
  let t3 := if pc = 0 then QIvl.const 0 else lamI.scale pc
  ((dForce7Ivl qI ic dic bd.1 bd.2 k).sub ((dLamI k).mul (qI bd.1 bd.2))).sub t3

/-- Interval enclosure for `tetDet6 (q 0) (q 1) (q 2) (q k)` (for `Strictly3D7`). -/
def tetDet6Ivl (p0 p1 p2 p3 : Fin 3 → QIvl) : QIvl :=
  let d10 := (p1 0).sub (p0 0); let d11 := (p1 1).sub (p0 1); let d12 := (p1 2).sub (p0 2)
  let d20 := (p2 0).sub (p0 0); let d21 := (p2 1).sub (p0 1); let d22 := (p2 2).sub (p0 2)
  let d30 := (p3 0).sub (p0 0); let d31 := (p3 1).sub (p0 1); let d32 := (p3 2).sub (p0 2)
  ((d10.mul ((d21.mul d32).sub (d22.mul d31))).sub
    (d11.mul ((d20.mul d32).sub (d22.mul d30)))).add
    (d12.mul ((d20.mul d31).sub (d21.mul d30)))

lemma tetDet6Ivl_sound {p0 p1 p2 p3 : Fin 3 → ℝ} {p0I p1I p2I p3I : Fin 3 → QIvl}
    (h0 : ∀ d, (p0I d).Mem (p0 d)) (h1 : ∀ d, (p1I d).Mem (p1 d))
    (h2 : ∀ d, (p2I d).Mem (p2 d)) (h3 : ∀ d, (p3I d).Mem (p3 d)) :
    (tetDet6Ivl p0I p1I p2I p3I).Mem (tetDet6 p0 p1 p2 p3) := by
  unfold tetDet6Ivl tetDet6
  have hd10 := (h1 0).mem_sub (h0 0); have hd11 := (h1 1).mem_sub (h0 1); have hd12 := (h1 2).mem_sub (h0 2)
  have hd20 := (h2 0).mem_sub (h0 0); have hd21 := (h2 1).mem_sub (h0 1); have hd22 := (h2 2).mem_sub (h0 2)
  have hd30 := (h3 0).mem_sub (h0 0); have hd31 := (h3 1).mem_sub (h0 1); have hd32 := (h3 2).mem_sub (h0 2)
  exact ((hd10.mem_mul ((hd21.mem_mul hd32).mem_sub (hd22.mem_mul hd31))).mem_sub
    (hd11.mem_mul ((hd20.mem_mul hd32).mem_sub (hd22.mem_mul hd30)))).mem_add
    (hd12.mem_mul ((hd20.mem_mul hd31).mem_sub (hd21.mem_mul hd30)))

/-- Normalized 21-squared-distance intervals `d_p / S` (`S = ∑ p, d_p`) for a box `qI`. -/
def normDistIvls7 (qI : Fin 7 → Fin 3 → QIvl) : Fin 21 → QIvl :=
  let rI := dist21Ivls qI
  let SI := QIvl.sumFin rI
  fun p => ⟨(rI p).lo / SI.hi, (rI p).hi / SI.lo⟩

/-! ## Section 4: `Gauge14Cert` & Universal Master Certification Theorem -/

/-- Complete finite rational certificate for a strictly 3D, nondegenerate equal-mass 7-body
central configuration in full 14-DOF gauge. Pre-rounded `F0B`, `JB`, and `ndB` keep all
14×14 matrix products and 190 pairwise cut checks fast in `decide +kernel`! -/
structure Gauge14Cert where
  x0   : Fin 14 → ℚ
  δ    : ℚ
  A    : Fin 14 → Fin 14 → ℚ
  B0   : Fin 14 → Fin 14 → ℚ
  ic0  : Fin 21 → QIvl
  icB  : Fin 21 → QIvl
  F0B  : Fin 14 → QIvl
  JB   : Fin 14 → Fin 14 → QIvl
  ndB  : Fin 21 → QIvl
  tetIdx : Fin 7 × Fin 7 × Fin 7 × Fin 7

def checkInvCubeAll (rI ic : Fin 21 → QIvl) : Bool :=
  (List.finRange 21).all fun p =>
    decide (0 < (rI p).lo) &&
    decide (0 < (ic p).lo) &&
    decide (0 < (ic p).hi) &&
    decide ((ic p).lo ^ 2 * (rI p).hi ^ 3 ≤ 1) &&
    decide (1 ≤ (ic p).hi ^ 2 * (rI p).lo ^ 3)

def Gauge14Cert.boxIvl (C : Gauge14Cert) (k : Fin 14) : QIvl :=
  ⟨C.x0 k - C.δ, C.x0 k + C.δ⟩

/-- Purely decidable rational validity checker (`decide +kernel`, zero `native_decide`). -/
def Gauge14Cert.valid (C : Gauge14Cert) : Bool :=
  let u0I : Fin 14 → QIvl := fun k => QIvl.const (C.x0 k)
  let q0I := gauge14PosIvl u0I
  let r0I := dist21Ivls q0I
  let lam0I := force7Ivl q0I C.ic0 0 0
  let uBI := C.boxIvl
  let qBI := gauge14PosIvl uBI
  let rBI := dist21Ivls qBI
  let dicB : Fin 21 → QIvl := fun p => QIvl.dInvCubeOf (rBI p) (C.icB p)
  let lamBI := force7Ivl qBI C.icB 0 0
  let dLamBI : Fin 14 → QIvl := fun k => dForce7Ivl qBI C.icB dicB 0 0 k
  let axI := (QIvl.const 1).sub (qBI 6 0)
  let det2I := (axI.mul ((uBI 1).sub (qBI 6 1))).add ((qBI 6 1).mul ((uBI 0).sub (qBI 6 0)))
  let tetI := tetDet6Ivl (qBI C.tetIdx.1) (qBI C.tetIdx.2.1) (qBI C.tetIdx.2.2.1) (qBI C.tetIdx.2.2.2)
  let rawNd := normDistIvls7 qBI
  decide (0 < C.δ) &&
  checkInvCubeAll r0I C.ic0 &&
  checkInvCubeAll rBI C.icB &&
  -- Non-degenerate gauge anchor (`ax ≠ 0`, `det2 ≠ 0`) and strict 3D tetrahedron (`tetDet6 ≠ 0`)
  (decide (0 < axI.lo) || decide (axI.hi < 0)) &&
  (decide (0 < det2I.lo) || decide (det2I.hi < 0)) &&
  (decide (0 < tetI.lo) || decide (tetI.hi < 0)) &&
  -- Pre-rounded `F0B`, `JB`, `ndB` validly enclose raw interval evaluations
  (List.finRange 14).all (fun r => (gauge14FIvl q0I C.ic0 lam0I r).subIvl (C.F0B r)) &&
  (List.finRange 14).all (fun r => (List.finRange 14).all fun k =>
    (gauge14JacIvl qBI C.icB dicB lamBI dLamBI r k).subIvl (C.JB r k)) &&
  (List.finRange 21).all (fun p => (rawNd p).subIvl (C.ndB p)) &&
  -- Center Newton step bound: `|∑ k, A i k * F0B k| ≤ δ / 2`
  (List.finRange 14).all (fun i =>
    decide ((QIvl.sumFin fun k => (C.F0B k).scale (C.A i k)).absMax ≤ C.δ / 2)) &&
  -- Contraction bound: `∑ j, |δ_ij - ∑ k, A i k * JB k j| ≤ 1 / 2`
  (List.finRange 14).all (fun i =>
    decide ((∑ j : Fin 14,
      ((if i = j then QIvl.const 1 else QIvl.const 0).sub
        (QIvl.sumFin fun k => (C.JB k j).scale (C.A i k))).absMax) ≤ 1 / 2)) &&
  -- Non-singularity of `A`: `∑ j, |δ_ij - ∑ k, B0 i k * A k j| ≤ 1 / 2`
  (List.finRange 14).all (fun i =>
    decide ((∑ j : Fin 14,
      |(if i = j then (1 : ℚ) else 0) - ∑ k : Fin 14, C.B0 i k * C.A k j|) ≤ 1 / 2))

private lemma list_all_finRange {n : ℕ} {P : Fin n → Bool}
    (h : (List.finRange n).all P = true) (i : Fin n) : P i = true := by
  exact List.all_eq_true.mp h i (List.mem_finRange i)

private lemma checkInvCubeAll_sound {q : Fin 7 → Fin 3 → ℝ} {qI : Fin 7 → Fin 3 → QIvl}
    {ic : Fin 21 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d))
    (hchk : checkInvCubeAll (dist21Ivls qI) ic = true) :
    (∀ i j : Fin 7, i ≠ j → 0 < distSq (q i) (q j)) ∧
    (∀ p : Fin 21, (ic p).Mem (invCube (distSq (q (pair21 p).1) (q (pair21 p).2)))) ∧
    (∀ p : Fin 21, (QIvl.dInvCubeOf (dist21Ivls qI p) (ic p)).Mem
      (dInvCube (distSq (q (pair21 p).1) (q (pair21 p).2)))) := by
  have hp_all : ∀ p : Fin 21,
      0 < (dist21Ivls qI p).lo ∧ 0 < (ic p).lo ∧ 0 < (ic p).hi ∧
      (ic p).lo ^ 2 * (dist21Ivls qI p).hi ^ 3 ≤ 1 ∧
      1 ≤ (ic p).hi ^ 2 * (dist21Ivls qI p).lo ^ 3 := by
    intro p
    have h := list_all_finRange hchk p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hcf : ∀ i j : Fin 7, i ≠ j → 0 < distSq (q i) (q j) := by
    intro i j hij
    have hne : pair21Idx i j ≠ none := fun h => hij ((pair21Idx_none_iff i j).mp h)
    cases hidx : pair21Idx i j with
    | none => exact absurd hidx hne
    | some p =>
      rw [pair21Idx_some_distSq q i j p hidx]
      have hmem : (dist21Ivls qI p).Mem (distSq (q (pair21 p).1) (q (pair21 p).2)) :=
        distSqIvl_sound hq (pair21 p).1 (pair21 p).2
      have hlo : (0 : ℝ) < ((dist21Ivls qI p).lo : ℝ) := by exact_mod_cast (hp_all p).1
      exact lt_of_lt_of_le hlo hmem.1
  have hic : ∀ p : Fin 21, (ic p).Mem (invCube (distSq (q (pair21 p).1) (q (pair21 p).2))) := by
    intro p
    have ⟨h1, h2, h3, h4, h5⟩ := hp_all p
    exact QIvl.mem_invCube (distSqIvl_sound hq (pair21 p).1 (pair21 p).2) h1 h2 h3 h4 h5
  have hdic : ∀ p : Fin 21, (QIvl.dInvCubeOf (dist21Ivls qI p) (ic p)).Mem
      (dInvCube (distSq (q (pair21 p).1) (q (pair21 p).2))) := by
    intro p
    have ⟨h1, h2, _, _, _⟩ := hp_all p
    exact QIvl.mem_dInvCube (distSqIvl_sound hq (pair21 p).1 (pair21 p).2) (hic p) h1 h2
  exact ⟨hcf, hic, hdic⟩

/-- **Universal Full-3D 14-DOF Equal-Mass Certification Theorem:**
Any rational certificate `C : Gauge14Cert` with `C.valid = true` produces an exact root
`ustar ∈ closedBox C.x0 C.δ` satisfying ALL 21 Cartesian Newtonian equations, strict 3D
non-coplanarity, full 14-dimensional Jacobian nondegeneracy, and certified box bounds! -/
theorem certify_gauge14_root (C : Gauge14Cert) (hval : C.valid = true) :
    ∃ u : Fin 14 → ℝ,
      u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ) ∧
      IsNewtonian7CC (gauge14Pos u) (fun _ => 1) (gauge14Lam u) ∧
      Strictly3D7 (gauge14Pos u) ∧
      (∀ v : Fin 14 → ℝ, (∀ r : Fin 14, ∑ k : Fin 14, gauge14Jac u r k * v k = 0) → v = 0) := by
  unfold Gauge14Cert.valid at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ_b, h0_chk⟩, hB_chk⟩, hax_b⟩, hdet2_b⟩, htet_b⟩, hF0_sub⟩, hJB_sub⟩, _hnd_sub⟩, hcenter_b⟩, hcontr_b⟩, hinv_b⟩
  have hδ_pos : (0 : ℝ) < (C.δ : ℝ) := by exact_mod_cast of_decide_eq_true hδ_b
  let x0R : Fin 14 → ℝ := fun k => (C.x0 k : ℝ)
  let AR : Fin 14 → Fin 14 → ℝ := fun i k => (C.A i k : ℝ)
  let B0R : Fin 14 → Fin 14 → ℝ := fun i k => (C.B0 i k : ℝ)
  let qBI := gauge14PosIvl C.boxIvl
  let rBI := dist21Ivls qBI
  let dicB : Fin 21 → QIvl := fun p => QIvl.dInvCubeOf (rBI p) (C.icB p)
  let lamBI := force7Ivl qBI C.icB 0 0
  let dLamBI : Fin 14 → QIvl := fun k => dForce7Ivl qBI C.icB dicB 0 0 k
  have hbox_mem : ∀ u ∈ closedBox x0R (C.δ : ℝ), ∀ k : Fin 14, (C.boxIvl k).Mem (u k) := by
    intro u hu k
    have hk := abs_le.mp (hu k)
    simp only [Gauge14Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  -- 1. Directional derivative along every segment in the box
  have hderiv : ∀ x ∈ closedBox x0R (C.δ : ℝ), ∀ y ∈ closedBox x0R (C.δ : ℝ),
      ∀ r : Fin 14, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => gauge14F (fun l => x l + s * (y l - x l)) r)
        (∑ k : Fin 14, gauge14Jac (fun l => x l + t * (y l - x l)) r k * (y k - x k)) t := by
    intro x hx y hy r t ht
    have hpt : (fun l => x l + t * (y l - x l)) ∈ closedBox x0R (C.δ : ℝ) :=
      closedBox_convex_seg hx hy ht.1 ht.2
    have hq := fun i d => gauge14PosIvl_sound (hbox_mem _ hpt) i d
    have ⟨hcf, _, _⟩ := checkInvCubeAll_sound hq hB_chk
    exact gauge14_hasDerivAt_seg x y t hcf r
  -- 2. Center Newton step bound
  have hcenter : ∀ i : Fin 14, |∑ k : Fin 14, AR i k * gauge14F x0R k| ≤ (C.δ : ℝ) / 2 := by
    intro i
    have hq0 := fun a d => gauge14PosIvl_sound (fun k => QIvl.mem_const (C.x0 k)) a d
    have ⟨_, hic0, _⟩ := checkInvCubeAll_sound hq0 h0_chk
    have hlam0 := force7Ivl_sound hq0 hic0 0 0
    have hF0_mem : ∀ k : Fin 14, (C.F0B k).Mem (gauge14F x0R k) := by
      intro k
      have hraw : (gauge14FIvl (gauge14PosIvl fun l => QIvl.const (C.x0 l)) C.ic0
          (force7Ivl (gauge14PosIvl fun l => QIvl.const (C.x0 l)) C.ic0 0 0) k).Mem (gauge14F x0R k) := by
        unfold gauge14FIvl gauge14F gauge14Lam
        exact (force7Ivl_sound hq0 hic0 (gauge14Var k).1 (gauge14Var k).2).mem_sub
          (hlam0.mem_mul (hq0 (gauge14Var k).1 (gauge14Var k).2))
      exact hraw.of_subIvl (list_all_finRange hF0_sub k)
    have hsum_mem : (QIvl.sumFin fun k => (C.F0B k).scale (C.A i k)).Mem
        (∑ k : Fin 14, AR i k * gauge14F x0R k) :=
      QIvl.mem_sumFin fun k => (hF0_mem k).mem_scale (C.A i k)
    have hleQ := of_decide_eq_true (list_all_finRange hcenter_b i)
    have hleR : ((QIvl.sumFin fun k => (C.F0B k).scale (C.A i k)).absMax : ℝ) ≤ (C.δ : ℝ) / 2 := by
      exact_mod_cast hleQ
    exact le_trans (QIvl.abs_le_absMax hsum_mem) hleR
  -- 3. Contraction bound on the entire box
  have hcontr : ∀ u ∈ closedBox x0R (C.δ : ℝ), ∀ i : Fin 14,
      ∑ j : Fin 14, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, AR i k * gauge14Jac u k j| ≤ 1 / 2 := by
    intro u hu i
    have hq := fun a d => gauge14PosIvl_sound (hbox_mem u hu) a d
    have ⟨_, hicB, hdicB⟩ := checkInvCubeAll_sound hq hB_chk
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
      exact hraw.of_subIvl (list_all_finRange (list_all_finRange hJB_sub r) k)
    have hleQ := of_decide_eq_true (list_all_finRange hcontr_b i)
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
        (∑ k : Fin 14, AR i k * gauge14Jac u k j) :=
      QIvl.mem_sumFin fun k => (hJ_mem k j).mem_scale (C.A i k)
    exact QIvl.abs_le_absMax (h1.mem_sub h2)
  -- 4. Non-singularity of `A`
  have hinv : ∀ i : Fin 14,
      ∑ j : Fin 14, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, B0R i k * AR k j| ≤ 1 / 2 := by
    intro i
    have hleQ := of_decide_eq_true (list_all_finRange hinv_b i)
    have hleR : (∑ j : Fin 14,
        |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 14, B0R i k * AR k j|) ≤ 1 / 2 := by
      have h0 : ((∑ j : Fin 14,
          |(if i = j then (1 : ℚ) else 0) - ∑ k : Fin 14, C.B0 i k * C.A k j| : ℚ) : ℝ) ≤ (1 / 2 : ℚ) := by
        exact_mod_cast hleQ
      simpa only [B0R, AR, Rat.cast_sum, Rat.cast_abs, Rat.cast_sub, Rat.cast_mul,
        apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using h0
    exact hleR
  -- 5. Invoke Banach–Krawczyk fixed-point theorem
  rcases banach_krawczyk_fin gauge14F gauge14Jac x0R (C.δ : ℝ) hδ_pos AR B0R hderiv hcenter hcontr hinv with
    ⟨u, hu_box, hu_zero, hu_nondeg⟩
  have hq := fun a d => gauge14PosIvl_sound (hbox_mem u hu_box) a d
  have ⟨hcf, _, _⟩ := checkInvCubeAll_sound hq hB_chk
  have h1_mem : (QIvl.const 1).Mem (1 : ℝ) := by simpa using QIvl.mem_const 1
  have hax : 1 - gauge14Pos u 6 0 ≠ 0 :=
    QIvl.ne_zero_of_pos_or_neg (h1_mem.mem_sub (hq 6 0)) hax_b
  have hdet2 : (1 - gauge14Pos u 6 0) * (u 1 - gauge14Pos u 6 1) +
      gauge14Pos u 6 1 * (u 0 - gauge14Pos u 6 0) ≠ 0 := by
    have hax_mem := h1_mem.mem_sub (hq 6 0)
    have hmem := (hax_mem.mem_mul ((hbox_mem u hu_box 1).mem_sub (hq 6 1))).mem_add
      ((hq 6 1).mem_mul ((hbox_mem u hu_box 0).mem_sub (hq 6 0)))
    exact QIvl.ne_zero_of_pos_or_neg hmem hdet2_b
  have hcc := gauge14_reconstruction_21eq u hcf hax hdet2 (fun k => congrFun hu_zero k)
  have h3d : Strictly3D7 (gauge14Pos u) := by
    refine ⟨C.tetIdx.1, C.tetIdx.2.1, C.tetIdx.2.2.1, C.tetIdx.2.2.2, ?_⟩
    have hmem := tetDet6Ivl_sound (hq C.tetIdx.1) (hq C.tetIdx.2.1) (hq C.tetIdx.2.2.1) (hq C.tetIdx.2.2.2)
    exact QIvl.ne_zero_of_pos_or_neg hmem htet_b
  exact ⟨u, hu_box, hcc, h3d, hu_nondeg⟩

/-! ## Section 5: Scale-, `O(3)`-, Translation-, and `S_7`-Invariant Cut-Witness Non-Similarity Theorem -/

/-- Sum of all 49 ordered pairwise squared distances `∑ i j, distSq (q i) (q j)`. -/
def totalDistSq7 (q : Fin 7 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7, distSq (q i) (q j)

/-- Exact invariance of the normalized pairwise squared-distance distribution under `AreSimilar7`. -/
theorem areSimilar7_card_lt_eq {p q : Fin 7 → Fin 3 → ℝ}
    (hsim : AreSimilar7 p q) (hq_pos : 0 < totalDistSq7 q) (t : ℝ) :
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
      fun ij => 2 * distSq (p ij.1) (p ij.2) / totalDistSq7 p < t).card =
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
      fun ij => 2 * distSq (q ij.1) (q ij.2) / totalDistSq7 q < t).card := by
  classical
  rcases hsim with ⟨s, σ, hs_pos, hdist⟩
  have htot : totalDistSq7 p = s * totalDistSq7 q := by
    unfold totalDistSq7
    have h1 : ∑ i : Fin 7, ∑ j : Fin 7, distSq (p i) (p j) =
        ∑ i : Fin 7, ∑ j : Fin 7, distSq (p (σ i)) (p (σ j)) := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => (Equiv.sum_comp σ fun j => distSq (p (σ i)) (p j)).symm
    rw [h1]
    simp_rw [hdist, ← Finset.mul_sum]
  symm
  refine Finset.card_bij (fun ij _ => (σ ij.1, σ ij.2)) ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    rw [hdist ij.1 ij.2, htot]
    have heq : 2 * (s * distSq (q ij.1) (q ij.2)) / (s * totalDistSq7 q) =
        2 * distSq (q ij.1) (q ij.2) / totalDistSq7 q := by
      have hs0 : s ≠ 0 := hs_pos.ne'
      have hq0 : totalDistSq7 q ≠ 0 := hq_pos.ne'
      field_simp [hs0, hq0]
    rwa [heq]
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (σ.injective hab.1) (σ.injective hab.2)
  · intro ab hab
    refine ⟨(σ.symm ab.1, σ.symm ab.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    have hd := hdist (σ.symm ab.1) (σ.symm ab.2)
    simp only [Equiv.apply_symm_apply] at hd
    rw [hd, htot] at hab
    have heq : 2 * (s * distSq (q (σ.symm ab.1)) (q (σ.symm ab.2))) / (s * totalDistSq7 q) =
        2 * distSq (q (σ.symm ab.1)) (q (σ.symm ab.2)) / totalDistSq7 q := by
      have hs0 : s ≠ 0 := hs_pos.ne'
      have hq0 : totalDistSq7 q ≠ 0 := hq_pos.ne'
      field_simp [hs0, hq0]
    rwa [heq] at hab

def countMinLt7 (nd : Fin 21 → QIvl) (t : ℚ) : ℕ :=
  ∑ p : Fin 21, if (nd p).hi < t then 1 else 0

def countMaxLt7 (nd : Fin 21 → QIvl) (t : ℚ) : ℕ :=
  ∑ p : Fin 21, if (nd p).lo < t then 1 else 0

def pairSeparated7 (ndA ndB : Fin 21 → QIvl) (t : ℚ) : Bool :=
  decide (0 < t) &&
    (decide (countMaxLt7 ndB t < countMinLt7 ndA t) || decide (countMaxLt7 ndA t < countMinLt7 ndB t))

private lemma pair21Idx_card_none :
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ij => pair21Idx ij.1 ij.2 = none).card = 7 := by
  decide

private lemma pair21Idx_card_some (p : Fin 21) :
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ij => pair21Idx ij.1 ij.2 = some p).card = 2 := by
  fin_cases p <;> decide

private lemma totalDistSq7_eq_two_sum21 (q : Fin 7 → Fin 3 → ℝ) :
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
    have heq := (pair21Idx_none_iff ij.1 ij.2).mp (Finset.mem_filter.mp hij).2
    rw [heq, distSq_self]
  rw [h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∑ ij ∈ Finset.univ.filter (fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p),
      distSq (q ij.1) (q ij.2) =
      ∑ _ij ∈ Finset.univ.filter (fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p),
        distSq (q (pair21 p).1) (q (pair21 p).2) :=
    Finset.sum_congr rfl fun ij hij => pair21Idx_some_distSq q ij.1 ij.2 p (Finset.mem_filter.mp hij).2
  rw [hconst, Finset.sum_const, pair21Idx_card_some p, nsmul_eq_mul]; norm_num

private lemma gauge14Cert_valid_icB_ndB {C : Gauge14Cert} (hval : C.valid = true) :
    checkInvCubeAll (dist21Ivls (gauge14PosIvl C.boxIvl)) C.icB = true ∧
    (List.finRange 21).all (fun p => (normDistIvls7 (gauge14PosIvl C.boxIvl) p).subIvl (C.ndB p)) = true := by
  unfold Gauge14Cert.valid at hval
  simp only [Bool.and_eq_true] at hval
  exact ⟨hval.1.1.1.1.1.1.1.1.1.2, hval.1.1.1.2⟩

lemma gauge14Cert_ndB_card_bounds (C : Gauge14Cert) (hval : C.valid = true)
    {u : Fin 14 → ℝ} (hu : u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ))
    {t : ℚ} (ht : 0 < t) :
    0 < totalDistSq7 (gauge14Pos u) ∧
    7 + 2 * countMinLt7 C.ndB t ≤
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        fun ij => 2 * distSq (gauge14Pos u ij.1) (gauge14Pos u ij.2) / totalDistSq7 (gauge14Pos u) < (t : ℝ)).card ∧
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        fun ij => 2 * distSq (gauge14Pos u ij.1) (gauge14Pos u ij.2) / totalDistSq7 (gauge14Pos u) < (t : ℝ)).card ≤
      7 + 2 * countMaxLt7 C.ndB t := by
  classical
  have ⟨hB_chk, hnd_sub⟩ := gauge14Cert_valid_icB_ndB hval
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
    have h := list_all_finRange hB_chk p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1.1.1
  have hd_pos : ∀ p : Fin 21, 0 < dR p := fun p => lt_of_lt_of_le (hr_pos p) (hd_mem p).1
  have hS_mem : SI.Mem SR := QIvl.mem_sumFin hd_mem
  have hSI_lo_pos : (0 : ℝ) < (SI.lo : ℝ) := by
    simp only [SI, QIvl.sumFin, Rat.cast_sum]
    exact Finset.sum_pos (fun p _ => hr_pos p) Finset.univ_nonempty
  have hSR_pos : 0 < SR := lt_of_lt_of_le hSI_lo_pos hS_mem.1
  have hSI_hi_pos : (0 : ℝ) < (SI.hi : ℝ) := lt_of_lt_of_le hSR_pos hS_mem.2
  have htot : totalDistSq7 q = 2 * SR := totalDistSq7_eq_two_sum21 q
  have hnd_mem : ∀ p : Fin 21, (C.ndB p).Mem (dR p / SR) := by
    intro p
    have hraw : (normDistIvls7 qBI p).Mem (dR p / SR) := by
      dsimp only [normDistIvls7, QIvl.Mem]
      simp only [Rat.cast_div]
      constructor
      · rw [div_le_div_iff₀ hSI_hi_pos hSR_pos]
        exact le_trans (mul_le_mul_of_nonneg_right (hd_mem p).1 hSR_pos.le)
          (mul_le_mul_of_nonneg_left hS_mem.2 (hd_pos p).le)
      · rw [div_le_div_iff₀ hSR_pos hSI_lo_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hS_mem.1 (hd_pos p).le)
          (mul_le_mul_of_nonneg_right (hd_mem p).2 hSR_pos.le)
    exact hraw.of_subIvl (list_all_finRange hnd_sub p)
  let P : Fin 7 × Fin 7 → Prop := fun ij => 2 * distSq (q ij.1) (q ij.2) / totalDistSq7 q < (t : ℝ)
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
    rw [hnone_eq]
    simp_rw [hsome_eq]
  have hnone : ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = none).filter P).card = 7 := by
    rw [Finset.filter_true_of_mem, pair21Idx_card_none]
    intro ij hij
    have heq := (pair21Idx_none_iff ij.1 ij.2).mp (Finset.mem_filter.mp hij).2
    dsimp only [P]; rw [heq, distSq_self]
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    simpa using htR
  have hsome_val : ∀ (p : Fin 21) (ij : Fin 7 × Fin 7), pair21Idx ij.1 ij.2 = some p →
      2 * distSq (q ij.1) (q ij.2) / totalDistSq7 q = dR p / SR := by
    intro p ij hcls
    rw [pair21Idx_some_distSq q ij.1 ij.2 p hcls, htot]
    have hS0 : SR ≠ 0 := hSR_pos.ne'
    dsimp only [dR]; field_simp [hS0]
  refine ⟨by rw [htot]; positivity, ?_, ?_⟩
  · rw [hpart, hnone]
    have hle : 2 * countMinLt7 C.ndB t ≤
        ∑ p : Fin 21, ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).filter P).card := by
      unfold countMinLt7
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hlt
      · have hltR : ((C.ndB p).hi : ℝ) < (t : ℝ) := by exact_mod_cast hlt
        have htrue : dR p / SR < (t : ℝ) := lt_of_le_of_lt (hnd_mem p).2 hltR
        rw [Finset.filter_true_of_mem, pair21Idx_card_some]
        · norm_num
        · intro ij hij; dsimp only [P]; rw [hsome_val p ij (Finset.mem_filter.mp hij).2]; exact htrue
      · simp
    omega
  · rw [hpart, hnone]
    have hge : ∑ p : Fin 21, ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).filter P).card ≤
        2 * countMaxLt7 C.ndB t := by
      unfold countMaxLt7
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hlt
      · calc ((Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).filter P).card
            ≤ (Finset.univ.filter fun ij : Fin 7 × Fin 7 => pair21Idx ij.1 ij.2 = some p).card :=
              Finset.card_filter_le _ _
          _ = 2 * 1 := by rw [pair21Idx_card_some p]
      · have hgeR : (t : ℝ) ≤ ((C.ndB p).lo : ℝ) := by
          have : t ≤ (C.ndB p).lo := le_of_not_gt hlt
          exact_mod_cast this
        have hfalse : ¬ (dR p / SR < (t : ℝ)) := not_lt.mpr (le_trans hgeR (hnd_mem p).1)
        rw [Finset.filter_false_of_mem]
        · simp
        · intro ij hij; dsimp only [P]; rw [hsome_val p ij (Finset.mem_filter.mp hij).2]; exact hfalse
    omega

/-- **Master Non-Similarity Theorem for Certified 7-Body Polyhedra:**
Any rational cut `t` accepted by `pairSeparated7 CA.ndB CB.ndB t = true` formally proves
`¬ AreSimilar7 (gauge14Pos uA) (gauge14Pos uB)` modulo ALL uniform scalings, `O(3)` isometries,
translations, and `S_7` body relabelings! -/
theorem not_areSimilar7_of_cut {CA CB : Gauge14Cert}
    (hA : CA.valid = true) (hB : CB.valid = true)
    {uA uB : Fin 14 → ℝ}
    (huA : uA ∈ closedBox (fun k => (CA.x0 k : ℝ)) (CA.δ : ℝ))
    (huB : uB ∈ closedBox (fun k => (CB.x0 k : ℝ)) (CB.δ : ℝ))
    {t : ℚ} (hsep : pairSeparated7 CA.ndB CB.ndB t = true) :
    ¬ AreSimilar7 (gauge14Pos uA) (gauge14Pos uB) := by
  unfold pairSeparated7 at hsep
  rcases Bool.and_eq_true_iff.mp hsep with ⟨ht_b, hcmp_b⟩
  have ht : 0 < t := of_decide_eq_true ht_b
  have ⟨_, hA_lo, hA_hi⟩ := gauge14Cert_ndB_card_bounds CA hA huA ht
  have ⟨hB_pos, hB_lo, hB_hi⟩ := gauge14Cert_ndB_card_bounds CB hB huB ht
  intro hsim
  have heq := areSimilar7_card_lt_eq hsim hB_pos (t : ℝ)
  rcases Bool.or_eq_true_iff.mp hcmp_b with h1 | h2
  · have hlt := of_decide_eq_true h1; omega
  · have hlt := of_decide_eq_true h2; omega

end Spatial7
