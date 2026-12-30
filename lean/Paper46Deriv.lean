import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-- Signed fixed-scale dyadic interval `[lo / D, hi / D]` with common scale `D > 0`. -/
structure DyadicIV where
  lo : ℤ
  hi : ℤ

namespace DyadicIV

/-- Real membership `lo ≤ D * x ≤ hi` (equivalently `lo / D ≤ x ≤ hi / D` when `0 < D`). -/
def Mem (D : ℤ) (u : DyadicIV) (x : ℝ) : Prop :=
  (u.lo : ℝ) ≤ (D : ℝ) * x ∧ (D : ℝ) * x ≤ (u.hi : ℝ)

/-- Exact integer embedding `n ↦ [n * D, n * D]` (matches `n << P` for `D = 2^P`). -/
def fromInt (D n : ℤ) : DyadicIV :=
  ⟨n * D, n * D⟩

/-- Interval negation `-[lo, hi] = [-hi, -lo]`. -/
def neg (u : DyadicIV) : DyadicIV :=
  ⟨-u.hi, -u.lo⟩

/-- Interval addition `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (u v : DyadicIV) : DyadicIV :=
  ⟨u.lo + v.lo, u.hi + v.hi⟩

/-- Interval subtraction `[a, b] - [c, d] = [a - d, b - c]`. -/
def sub (u v : DyadicIV) : DyadicIV :=
  ⟨u.lo - v.hi, u.hi - v.lo⟩

/-- Exact signed integer scaling of a dyadic interval. -/
def scaleInt (u : DyadicIV) (k : ℤ) : DyadicIV :=
  if 0 ≤ k then ⟨k * u.lo, k * u.hi⟩ else ⟨k * u.hi, k * u.lo⟩

/-- Outward-rounded interval multiplication at common scale `D`. -/
def mul (D : ℤ) (u v : DyadicIV) : DyadicIV :=
  let p1 := u.lo * v.lo
  let p2 := u.lo * v.hi
  let p3 := u.hi * v.lo
  let p4 := u.hi * v.hi
  let pmin := min (min (min p1 p2) p3) p4
  let pmax := max (max (max p1 p2) p3) p4
  ⟨Int.ediv pmin D, -((-pmax) / D)⟩

private theorem mul_ediv_le (n D : ℤ) (hD : 0 < D) : D * Int.ediv n D ≤ n := by
  have hdiv : D * (n / D) + n % D = n := Int.mul_ediv_add_emod n D
  have hmod : 0 ≤ n % D := @Int.emod_nonneg n D (ne_of_gt hD)
  change D * (n / D) ≤ n
  linarith

private theorem le_mul_cdiv (n D : ℤ) (hD : 0 < D) : n ≤ D * (-((-n) / D)) := by
  have h : D * ((-n) / D) ≤ -n := mul_ediv_le (-n) D hD
  rw [mul_neg]
  linarith

private theorem le_of_mul_le_mul_pos_left {a b c : ℝ} (ha : 0 < a) (h : a * b ≤ a * c) :
    b ≤ c := by
  cases lt_or_ge c b with
  | inl hcb =>
    have hpos : 0 < a * (b - c) := mul_pos ha (by linarith)
    rw [mul_sub] at hpos
    linarith
  | inr hbc => exact hbc

private theorem le_mul_of_endpoints {L t c d y : ℝ}
    (hcy : c ≤ y) (hyd : y ≤ d) (hc : L ≤ t * c) (hd : L ≤ t * d) :
    L ≤ t * y := by
  cases le_total 0 t with
  | inl ht => exact le_trans hc (mul_le_mul_of_nonneg_left hcy ht)
  | inr ht => exact le_trans hd (mul_le_mul_of_nonpos_left hyd ht)

private theorem le_mul_mul_of_endpoints {L a b c d x y : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d)
    (h1 : L ≤ a * c) (h2 : L ≤ a * d) (h3 : L ≤ b * c) (h4 : L ≤ b * d) :
    L ≤ x * y := by
  cases le_total 0 y with
  | inl hy =>
    exact le_trans (le_mul_of_endpoints hcy hyd h1 h2) (mul_le_mul_of_nonneg_right hax hy)
  | inr hy =>
    exact le_trans (le_mul_of_endpoints hcy hyd h3 h4) (mul_le_mul_of_nonpos_right hxb hy)

private theorem mul_le_of_endpoints {U t c d y : ℝ}
    (hcy : c ≤ y) (hyd : y ≤ d) (hc : t * c ≤ U) (hd : t * d ≤ U) :
    t * y ≤ U := by
  cases le_total 0 t with
  | inl ht => exact le_trans (mul_le_mul_of_nonneg_left hyd ht) hd
  | inr ht => exact le_trans (mul_le_mul_of_nonpos_left hcy ht) hc

private theorem mul_mul_le_of_endpoints {U a b c d x y : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d)
    (h1 : a * c ≤ U) (h2 : a * d ≤ U) (h3 : b * c ≤ U) (h4 : b * d ≤ U) :
    x * y ≤ U := by
  cases le_total 0 y with
  | inl hy =>
    exact le_trans (mul_le_mul_of_nonneg_right hxb hy) (mul_le_of_endpoints hcy hyd h3 h4)
  | inr hy =>
    exact le_trans (mul_le_mul_of_nonpos_right hax hy) (mul_le_of_endpoints hcy hyd h1 h2)

theorem lo_le_hi_of_mem (D : ℤ) (u : DyadicIV) (x : ℝ) (hu : Mem D u x) :
    u.lo ≤ u.hi := by
  have h : (u.lo : ℝ) ≤ (u.hi : ℝ) := le_trans hu.1 hu.2
  exact_mod_cast h

theorem mem_iff_div (D : ℤ) (hD : 0 < D) (u : DyadicIV) (x : ℝ) :
    Mem D u x ↔ (u.lo : ℝ) / (D : ℝ) ≤ x ∧ x ≤ (u.hi : ℝ) / (D : ℝ) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [Mem, div_le_iff₀ hDr, le_div_iff₀ hDr, mul_comm x (D : ℝ)]

theorem fromInt_mem (D n : ℤ) : Mem D (fromInt D n) (n : ℝ) := by
  have h : ((n * D : ℤ) : ℝ) = (D : ℝ) * (n : ℝ) := by
    rw [Int.cast_mul, mul_comm]
  exact ⟨le_of_eq h, le_of_eq h.symm⟩

theorem neg_mem (D : ℤ) (u : DyadicIV) (x : ℝ) (hu : Mem D u x) :
    Mem D (neg u) (-x) := by
  constructor
  · change ((-u.hi : ℤ) : ℝ) ≤ (D : ℝ) * (-x)
    rw [Int.cast_neg, mul_neg]
    exact neg_le_neg hu.2
  · change (D : ℝ) * (-x) ≤ ((-u.lo : ℤ) : ℝ)
    rw [Int.cast_neg, mul_neg]
    exact neg_le_neg hu.1

theorem add_mem (D : ℤ) (u v : DyadicIV) (x y : ℝ)
    (hu : Mem D u x) (hv : Mem D v y) :
    Mem D (add u v) (x + y) := by
  constructor
  · change ((u.lo + v.lo : ℤ) : ℝ) ≤ (D : ℝ) * (x + y)
    rw [Int.cast_add, mul_add]
    exact add_le_add hu.1 hv.1
  · change (D : ℝ) * (x + y) ≤ ((u.hi + v.hi : ℤ) : ℝ)
    rw [Int.cast_add, mul_add]
    exact add_le_add hu.2 hv.2

theorem sub_mem (D : ℤ) (u v : DyadicIV) (x y : ℝ)
    (hu : Mem D u x) (hv : Mem D v y) :
    Mem D (sub u v) (x - y) := by
  constructor
  · change ((u.lo - v.hi : ℤ) : ℝ) ≤ (D : ℝ) * (x - y)
    rw [Int.cast_sub, mul_sub]
    exact sub_le_sub hu.1 hv.2
  · change (D : ℝ) * (x - y) ≤ ((u.hi - v.lo : ℤ) : ℝ)
    rw [Int.cast_sub, mul_sub]
    exact sub_le_sub hu.2 hv.1

theorem scaleInt_mem (D : ℤ) (u : DyadicIV) (k : ℤ) (x : ℝ) (hu : Mem D u x) :
    Mem D (scaleInt u k) ((k : ℝ) * x) := by
  have hcomm : (D : ℝ) * ((k : ℝ) * x) = (k : ℝ) * ((D : ℝ) * x) := by ring
  cases lt_or_ge k 0 with
  | inr hk =>
    have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdef : scaleInt u k = ⟨k * u.lo, k * u.hi⟩ := by
      unfold scaleInt
      exact ite_eq_left hk
    rw [hdef]
    constructor
    · change ((k * u.lo : ℤ) : ℝ) ≤ (D : ℝ) * ((k : ℝ) * x)
      rw [Int.cast_mul, hcomm]
      exact mul_le_mul_of_nonneg_left hu.1 hkr
    · change (D : ℝ) * ((k : ℝ) * x) ≤ ((k * u.hi : ℤ) : ℝ)
      rw [Int.cast_mul, hcomm]
      exact mul_le_mul_of_nonneg_left hu.2 hkr
  | inl hk =>
    have hnot : ¬ 0 ≤ k := fun h => by linarith
    have hk' : k ≤ 0 := le_of_lt hk
    have hkr : (k : ℝ) ≤ (0 : ℝ) := by exact_mod_cast hk'
    have hdef : scaleInt u k = ⟨k * u.hi, k * u.lo⟩ := by
      unfold scaleInt
      exact ite_eq_right hnot
    rw [hdef]
    constructor
    · change ((k * u.hi : ℤ) : ℝ) ≤ (D : ℝ) * ((k : ℝ) * x)
      rw [Int.cast_mul, hcomm]
      exact mul_le_mul_of_nonpos_left hu.2 hkr
    · change (D : ℝ) * ((k : ℝ) * x) ≤ ((k * u.lo : ℤ) : ℝ)
      rw [Int.cast_mul, hcomm]
      exact mul_le_mul_of_nonpos_left hu.1 hkr

theorem mul_mem (D : ℤ) (hD : 0 < D) (u v : DyadicIV) (x y : ℝ)
    (hu : Mem D u x) (hv : Mem D v y) :
    Mem D (mul D u v) (x * y) := by
  let p1 : ℤ := u.lo * v.lo
  let p2 : ℤ := u.lo * v.hi
  let p3 : ℤ := u.hi * v.lo
  let p4 : ℤ := u.hi * v.hi
  let pmin : ℤ := min (min (min p1 p2) p3) p4
  let pmax : ℤ := max (max (max p1 p2) p3) p4
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hxy : ((D : ℝ) * x) * ((D : ℝ) * y) = (D : ℝ) * ((D : ℝ) * (x * y)) := by ring
  constructor
  · change ((Int.ediv pmin D : ℤ) : ℝ) ≤ (D : ℝ) * (x * y)
    have hmin123 : pmin ≤ min (min p1 p2) p3 := min_le_left (min (min p1 p2) p3) p4
    have hmin12 : pmin ≤ min p1 p2 := le_trans hmin123 (min_le_left (min p1 p2) p3)
    have hp1 : pmin ≤ u.lo * v.lo := le_trans hmin12 (min_le_left p1 p2)
    have hp2 : pmin ≤ u.lo * v.hi := le_trans hmin12 (min_le_right p1 p2)
    have hp3 : pmin ≤ u.hi * v.lo := le_trans hmin123 (min_le_right (min p1 p2) p3)
    have hp4 : pmin ≤ u.hi * v.hi := min_le_right (min (min p1 p2) p3) p4
    have hlo_int : D * Int.ediv pmin D ≤ pmin := mul_ediv_le pmin D hD
    have hlo_real : (D : ℝ) * ((Int.ediv pmin D : ℤ) : ℝ) ≤ (pmin : ℝ) := by
      exact_mod_cast hlo_int
    have hprod : (pmin : ℝ) ≤ ((D : ℝ) * x) * ((D : ℝ) * y) :=
      le_mul_mul_of_endpoints hu.1 hu.2 hv.1 hv.2
        (by exact_mod_cast hp1) (by exact_mod_cast hp2)
        (by exact_mod_cast hp3) (by exact_mod_cast hp4)
    have hscaled : (D : ℝ) * ((Int.ediv pmin D : ℤ) : ℝ) ≤ (D : ℝ) * ((D : ℝ) * (x * y)) := by
      rw [← hxy]
      exact le_trans hlo_real hprod
    exact le_of_mul_le_mul_pos_left hDr hscaled
  · change (D : ℝ) * (x * y) ≤ ((-((-pmax) / D) : ℤ) : ℝ)
    have hmax123 : max (max p1 p2) p3 ≤ pmax := le_max_left (max (max p1 p2) p3) p4
    have hmax12 : max p1 p2 ≤ pmax := le_trans (le_max_left (max p1 p2) p3) hmax123
    have hp1 : u.lo * v.lo ≤ pmax := le_trans (le_max_left p1 p2) hmax12
    have hp2 : u.lo * v.hi ≤ pmax := le_trans (le_max_right p1 p2) hmax12
    have hp3 : u.hi * v.lo ≤ pmax := le_trans (le_max_right (max p1 p2) p3) hmax123
    have hp4 : u.hi * v.hi ≤ pmax := le_max_right (max (max p1 p2) p3) p4
    have hhi_int : pmax ≤ D * (-((-pmax) / D)) := le_mul_cdiv pmax D hD
    have hhi_real : (pmax : ℝ) ≤ (D : ℝ) * ((-((-pmax) / D) : ℤ) : ℝ) := by
      exact_mod_cast hhi_int
    have hprod : ((D : ℝ) * x) * ((D : ℝ) * y) ≤ (pmax : ℝ) :=
      mul_mul_le_of_endpoints hu.1 hu.2 hv.1 hv.2
        (by exact_mod_cast hp1) (by exact_mod_cast hp2)
        (by exact_mod_cast hp3) (by exact_mod_cast hp4)
    have hscaled : (D : ℝ) * ((D : ℝ) * (x * y)) ≤ (D : ℝ) * ((-((-pmax) / D) : ℤ) : ℝ) := by
      rw [← hxy]
      exact le_trans hprod hhi_real
    exact le_of_mul_le_mul_pos_left hDr hscaled

end DyadicIV

#print axioms DyadicIV
#print axioms DyadicIV.Mem
#print axioms DyadicIV.fromInt
#print axioms DyadicIV.neg
#print axioms DyadicIV.add
#print axioms DyadicIV.sub
#print axioms DyadicIV.scaleInt
#print axioms DyadicIV.mul
#print axioms DyadicIV.lo_le_hi_of_mem
#print axioms DyadicIV.mem_iff_div
#print axioms DyadicIV.fromInt_mem
#print axioms DyadicIV.neg_mem
#print axioms DyadicIV.add_mem
#print axioms DyadicIV.sub_mem
#print axioms DyadicIV.scaleInt_mem
#print axioms DyadicIV.mul_mem


namespace DyadicCheb

/-- Explicit real recurrence for the Chebyshev value sequence used by the witness verifier.
Identification with the analytic Chebyshev polynomial is not proved or claimed here. -/
noncomputable def chebReal (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => (2 * x) * chebReal x (n + 1) - chebReal x n

/-- Explicit real recurrence for the first-derivative sequence used by the witness verifier.
Identification with the analytic derivative of `chebReal` is not proved or claimed here. -/
noncomputable def chebD1Real (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (2 * chebReal x (n + 1) + (2 * x) * chebD1Real x (n + 1)) - chebD1Real x n

/-- Explicit real recurrence for the second-derivative sequence used by the witness verifier.
Identification with the analytic second derivative of `chebReal` is not proved or claimed here. -/
noncomputable def chebD2Real (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    (4 * chebD1Real x (n + 1) + (2 * x) * chebD2Real x (n + 1)) - chebD2Real x n

theorem chebReal_zero (x : ℝ) : chebReal x 0 = 1 := by
  conv_lhs => unfold chebReal


theorem chebReal_one (x : ℝ) : chebReal x 1 = x := by
  conv_lhs => unfold chebReal


theorem chebReal_succ_succ (x : ℝ) (n : ℕ) :
    chebReal x (n + 2) = (2 * x) * chebReal x (n + 1) - chebReal x n := by
  conv_lhs => unfold chebReal


theorem chebD1Real_zero (x : ℝ) : chebD1Real x 0 = 0 := by
  conv_lhs => unfold chebD1Real


theorem chebD1Real_one (x : ℝ) : chebD1Real x 1 = 1 := by
  conv_lhs => unfold chebD1Real


theorem chebD1Real_succ_succ (x : ℝ) (n : ℕ) :
    chebD1Real x (n + 2) =
      (2 * chebReal x (n + 1) + (2 * x) * chebD1Real x (n + 1)) - chebD1Real x n := by
  conv_lhs => unfold chebD1Real


theorem chebD2Real_zero (x : ℝ) : chebD2Real x 0 = 0 := by
  conv_lhs => unfold chebD2Real


theorem chebD2Real_one (x : ℝ) : chebD2Real x 1 = 0 := by
  conv_lhs => unfold chebD2Real


theorem chebD2Real_succ_succ (x : ℝ) (n : ℕ) :
    chebD2Real x (n + 2) =
      (4 * chebD1Real x (n + 1) + (2 * x) * chebD2Real x (n + 1)) - chebD2Real x n := by
  conv_lhs => unfold chebD2Real


/-- Six-component dyadic state `(T_n, T_{n+1}, T'_n, T'_{n+1}, T''_n, T''_{n+1})`
matching the loop variables in `cheb_odd_iv`. -/
structure ChebIVState where
  tPrev : DyadicIV
  tCurr : DyadicIV
  tpPrev : DyadicIV
  tpCurr : DyadicIV
  tppPrev : DyadicIV
  tppCurr : DyadicIV

/-- One iteration of the outward-rounded recurrences in `cheb_odd_iv`,
preserving exact Python operation and evaluation order. -/
def chebStepIV (D : ℤ) (twoX : DyadicIV) (s : ChebIVState) : ChebIVState :=
  { tPrev := s.tCurr
    tCurr := DyadicIV.sub (DyadicIV.mul D twoX s.tCurr) s.tPrev
    tpPrev := s.tpCurr
    tpCurr :=
      DyadicIV.sub
        (DyadicIV.add (DyadicIV.scaleInt s.tCurr 2) (DyadicIV.mul D twoX s.tpCurr))
        s.tpPrev
    tppPrev := s.tppCurr
    tppCurr :=
      DyadicIV.sub
        (DyadicIV.add (DyadicIV.scaleInt s.tpCurr 4) (DyadicIV.mul D twoX s.tppCurr))
        s.tppPrev }

/-- `n` steps of `chebStepIV` with precomputed `twoX`, starting from the initial values
`(1, X, 0, 1, 0, 0)`. -/
def chebStateAuxIV (D : ℤ) (twoX X : DyadicIV) : ℕ → ChebIVState
  | 0 =>
    { tPrev := DyadicIV.fromInt D 1
      tCurr := X
      tpPrev := DyadicIV.fromInt D 0
      tpCurr := DyadicIV.fromInt D 1
      tppPrev := DyadicIV.fromInt D 0
      tppCurr := DyadicIV.fromInt D 0 }
  | n + 1 => chebStepIV D twoX (chebStateAuxIV D twoX X n)

/-- Dyadic recurrence state at step `n`, computing `twoX := DyadicIV.scaleInt X 2` once. -/
def chebStateIV (D : ℤ) (X : DyadicIV) (n : ℕ) : ChebIVState :=
  chebStateAuxIV D (DyadicIV.scaleInt X 2) X n

/-- Dyadic enclosure for `chebReal x n`. -/
def chebIV (D : ℤ) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  (chebStateIV D X n).tPrev

/-- Dyadic enclosure for `chebD1Real x n`. -/
def chebD1IV (D : ℤ) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  (chebStateIV D X n).tpPrev

/-- Dyadic enclosure for `chebD2Real x n`. -/
def chebD2IV (D : ℤ) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  (chebStateIV D X n).tppPrev

theorem chebIV_zero (D : ℤ) (X : DyadicIV) :
    chebIV D X 0 = DyadicIV.fromInt D 1 := rfl

theorem chebIV_one (D : ℤ) (X : DyadicIV) :
    chebIV D X 1 = X := rfl

theorem chebIV_succ_succ (D : ℤ) (X : DyadicIV) (n : ℕ) :
    chebIV D X (n + 2) =
      DyadicIV.sub
        (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebIV D X (n + 1)))
        (chebIV D X n) := rfl

theorem chebD1IV_zero (D : ℤ) (X : DyadicIV) :
    chebD1IV D X 0 = DyadicIV.fromInt D 0 := rfl

theorem chebD1IV_one (D : ℤ) (X : DyadicIV) :
    chebD1IV D X 1 = DyadicIV.fromInt D 1 := rfl

theorem chebD1IV_succ_succ (D : ℤ) (X : DyadicIV) (n : ℕ) :
    chebD1IV D X (n + 2) =
      DyadicIV.sub
        (DyadicIV.add
          (DyadicIV.scaleInt (chebIV D X (n + 1)) 2)
          (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebD1IV D X (n + 1))))
        (chebD1IV D X n) := rfl

theorem chebD2IV_zero (D : ℤ) (X : DyadicIV) :
    chebD2IV D X 0 = DyadicIV.fromInt D 0 := rfl

theorem chebD2IV_one (D : ℤ) (X : DyadicIV) :
    chebD2IV D X 1 = DyadicIV.fromInt D 0 := rfl

theorem chebD2IV_succ_succ (D : ℤ) (X : DyadicIV) (n : ℕ) :
    chebD2IV D X (n + 2) =
      DyadicIV.sub
        (DyadicIV.add
          (DyadicIV.scaleInt (chebD1IV D X (n + 1)) 4)
          (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebD2IV D X (n + 1))))
        (chebD2IV D X n) := rfl

theorem chebStateIV_tCurr_eq (D : ℤ) (X : DyadicIV) (n : ℕ) :
    (chebStateIV D X n).tCurr = chebIV D X (n + 1) := rfl

theorem chebStateIV_tpCurr_eq (D : ℤ) (X : DyadicIV) (n : ℕ) :
    (chebStateIV D X n).tpCurr = chebD1IV D X (n + 1) := rfl

theorem chebStateIV_tppCurr_eq (D : ℤ) (X : DyadicIV) (n : ℕ) :
    (chebStateIV D X n).tppCurr = chebD2IV D X (n + 1) := rfl

/-- Simultaneous induction proving enclosure for all six state components
(`n` and `n + 1` of the value, first-derivative, and second-derivative recurrences),
using only `0 < D` and `DyadicIV.Mem D X x`. -/
theorem chebStateIV_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebStateIV D X n).tPrev (chebReal x n) ∧
    DyadicIV.Mem D (chebStateIV D X n).tCurr (chebReal x (n + 1)) ∧
    DyadicIV.Mem D (chebStateIV D X n).tpPrev (chebD1Real x n) ∧
    DyadicIV.Mem D (chebStateIV D X n).tpCurr (chebD1Real x (n + 1)) ∧
    DyadicIV.Mem D (chebStateIV D X n).tppPrev (chebD2Real x n) ∧
    DyadicIV.Mem D (chebStateIV D X n).tppCurr (chebD2Real x (n + 1)) := by
  have h0 : ((0 : ℤ) : ℝ) = 0 := by norm_num
  have h1 : ((1 : ℤ) : ℝ) = 1 := by norm_num
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  have h4 : ((4 : ℤ) : ℝ) = 4 := by norm_num
  have h2X : DyadicIV.Mem D (DyadicIV.scaleInt X 2) (2 * x) := by
    have h := DyadicIV.scaleInt_mem D X 2 x hX
    rw [h2] at h
    exact h
  induction n with
  | zero =>
    have hT0 : DyadicIV.Mem D (DyadicIV.fromInt D 1) (chebReal x 0) := by
      rw [chebReal_zero]
      have h := DyadicIV.fromInt_mem D 1
      rw [h1] at h
      exact h
    have hT1 : DyadicIV.Mem D X (chebReal x 1) := by
      rw [chebReal_one]
      exact hX
    have hTp0 : DyadicIV.Mem D (DyadicIV.fromInt D 0) (chebD1Real x 0) := by
      rw [chebD1Real_zero]
      have h := DyadicIV.fromInt_mem D 0
      rw [h0] at h
      exact h
    have hTp1 : DyadicIV.Mem D (DyadicIV.fromInt D 1) (chebD1Real x 1) := by
      rw [chebD1Real_one]
      have h := DyadicIV.fromInt_mem D 1
      rw [h1] at h
      exact h
    have hTpp0 : DyadicIV.Mem D (DyadicIV.fromInt D 0) (chebD2Real x 0) := by
      rw [chebD2Real_zero]
      have h := DyadicIV.fromInt_mem D 0
      rw [h0] at h
      exact h
    have hTpp1 : DyadicIV.Mem D (DyadicIV.fromInt D 0) (chebD2Real x 1) := by
      rw [chebD2Real_one]
      have h := DyadicIV.fromInt_mem D 0
      rw [h0] at h
      exact h
    exact ⟨hT0, hT1, hTp0, hTp1, hTpp0, hTpp1⟩
  | succ n ih =>
    have ⟨ht0, ht1, htp0, htp1, htpp0, htpp1⟩ := ih
    have ht2 :
        DyadicIV.Mem D
          (DyadicIV.sub
            (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebStateIV D X n).tCurr)
            (chebStateIV D X n).tPrev)
          (chebReal x (n + 2)) := by
      rw [chebReal_succ_succ]
      exact DyadicIV.sub_mem D _ _ _ _
        (DyadicIV.mul_mem D hD _ _ _ _ h2X ht1)
        ht0
    have htp2 :
        DyadicIV.Mem D
          (DyadicIV.sub
            (DyadicIV.add
              (DyadicIV.scaleInt (chebStateIV D X n).tCurr 2)
              (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebStateIV D X n).tpCurr))
            (chebStateIV D X n).tpPrev)
          (chebD1Real x (n + 2)) := by
      rw [chebD1Real_succ_succ]
      have h2t :
          DyadicIV.Mem D (DyadicIV.scaleInt (chebStateIV D X n).tCurr 2)
            (2 * chebReal x (n + 1)) := by
        have h := DyadicIV.scaleInt_mem D (chebStateIV D X n).tCurr 2 (chebReal x (n + 1)) ht1
        rw [h2] at h
        exact h
      exact DyadicIV.sub_mem D _ _ _ _
        (DyadicIV.add_mem D _ _ _ _ h2t (DyadicIV.mul_mem D hD _ _ _ _ h2X htp1))
        htp0
    have htpp2 :
        DyadicIV.Mem D
          (DyadicIV.sub
            (DyadicIV.add
              (DyadicIV.scaleInt (chebStateIV D X n).tpCurr 4)
              (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebStateIV D X n).tppCurr))
            (chebStateIV D X n).tppPrev)
          (chebD2Real x (n + 2)) := by
      rw [chebD2Real_succ_succ]
      have h4tp :
          DyadicIV.Mem D (DyadicIV.scaleInt (chebStateIV D X n).tpCurr 4)
            (4 * chebD1Real x (n + 1)) := by
        have h :=
          DyadicIV.scaleInt_mem D (chebStateIV D X n).tpCurr 4 (chebD1Real x (n + 1)) htp1
        rw [h4] at h
        exact h
      exact DyadicIV.sub_mem D _ _ _ _
        (DyadicIV.add_mem D _ _ _ _ h4tp (DyadicIV.mul_mem D hD _ _ _ _ h2X htpp1))
        htpp0
    exact ⟨ht1, ht2, htp1, htp2, htpp1, htpp2⟩

/-- Simultaneous soundness of all three dyadic enclosures for any `n : ℕ`. -/
theorem chebIV_mem_all (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebIV D X n) (chebReal x n) ∧
    DyadicIV.Mem D (chebD1IV D X n) (chebD1Real x n) ∧
    DyadicIV.Mem D (chebD2IV D X n) (chebD2Real x n) := by
  have h := chebStateIV_mem D hD X x hX n
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩

/-- Soundness of the Chebyshev value recurrence enclosure for any `n : ℕ`. -/
theorem chebIV_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebIV D X n) (chebReal x n) :=
  (chebIV_mem_all D hD X x hX n).1

/-- Soundness of the first-derivative recurrence enclosure for any `n : ℕ`. -/
theorem chebD1IV_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebD1IV D X n) (chebD1Real x n) :=
  (chebIV_mem_all D hD X x hX n).2.1

/-- Soundness of the second-derivative recurrence enclosure for any `n : ℕ`. -/
theorem chebD2IV_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebD2IV D X n) (chebD2Real x n) :=
  (chebIV_mem_all D hD X x hX n).2.2

/-- Soundness of all three dyadic enclosures at odd indices `2 * k + 1`,
corresponding to `T_odd[k]`, `Tp_odd[k]`, and `Tpp_odd[k]` in `cheb_odd_iv`. -/
theorem chebIV_odd_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (k : ℕ) :
    DyadicIV.Mem D (chebIV D X (2 * k + 1)) (chebReal x (2 * k + 1)) ∧
    DyadicIV.Mem D (chebD1IV D X (2 * k + 1)) (chebD1Real x (2 * k + 1)) ∧
    DyadicIV.Mem D (chebD2IV D X (2 * k + 1)) (chebD2Real x (2 * k + 1)) :=
  chebIV_mem_all D hD X x hX (2 * k + 1)

end DyadicCheb

#print axioms DyadicCheb.chebReal
#print axioms DyadicCheb.chebD1Real
#print axioms DyadicCheb.chebD2Real
#print axioms DyadicCheb.chebReal_zero
#print axioms DyadicCheb.chebReal_one
#print axioms DyadicCheb.chebReal_succ_succ
#print axioms DyadicCheb.chebD1Real_zero
#print axioms DyadicCheb.chebD1Real_one
#print axioms DyadicCheb.chebD1Real_succ_succ
#print axioms DyadicCheb.chebD2Real_zero
#print axioms DyadicCheb.chebD2Real_one
#print axioms DyadicCheb.chebD2Real_succ_succ
#print axioms DyadicCheb.ChebIVState
#print axioms DyadicCheb.chebStepIV
#print axioms DyadicCheb.chebStateAuxIV
#print axioms DyadicCheb.chebStateIV
#print axioms DyadicCheb.chebIV
#print axioms DyadicCheb.chebD1IV
#print axioms DyadicCheb.chebD2IV
#print axioms DyadicCheb.chebIV_zero
#print axioms DyadicCheb.chebIV_one
#print axioms DyadicCheb.chebIV_succ_succ
#print axioms DyadicCheb.chebD1IV_zero
#print axioms DyadicCheb.chebD1IV_one
#print axioms DyadicCheb.chebD1IV_succ_succ
#print axioms DyadicCheb.chebD2IV_zero
#print axioms DyadicCheb.chebD2IV_one
#print axioms DyadicCheb.chebD2IV_succ_succ
#print axioms DyadicCheb.chebStateIV_tCurr_eq
#print axioms DyadicCheb.chebStateIV_tpCurr_eq
#print axioms DyadicCheb.chebStateIV_tppCurr_eq
#print axioms DyadicCheb.chebStateIV_mem
#print axioms DyadicCheb.chebIV_mem_all
#print axioms DyadicCheb.chebIV_mem
#print axioms DyadicCheb.chebD1IV_mem
#print axioms DyadicCheb.chebD2IV_mem
#print axioms DyadicCheb.chebIV_odd_mem


namespace DyadicChebSums

/-- Primitive-recursive real accumulator starting from `init` and adding `term k`
for `k = 0, ..., n - 1` in left-to-right loop order. -/
noncomputable def realSumFrom (init : ℝ) (term : ℕ → ℝ) : ℕ → ℝ
  | 0 => init
  | n + 1 => realSumFrom init term n + term n

theorem realSumFrom_zero (init : ℝ) (term : ℕ → ℝ) :
    realSumFrom init term 0 = init := rfl

theorem realSumFrom_succ (init : ℝ) (term : ℕ → ℝ) (n : ℕ) :
    realSumFrom init term (n + 1) = realSumFrom init term n + term n := rfl

/-- Separating the initial real offset from the zero-initialized sum. -/
theorem realSumFrom_eq_add_zero (init : ℝ) (term : ℕ → ℝ) (n : ℕ) :
    realSumFrom init term n = init + realSumFrom 0 term n := by
  induction n with
  | zero =>
    rw [realSumFrom_zero, realSumFrom_zero]
    ring
  | succ n ih =>
    rw [realSumFrom_succ, realSumFrom_succ, ih]
    ring

/-- Congruence for `realSumFrom` on active indices `0 ≤ k < n`. -/
theorem realSumFrom_congr (init : ℝ) (term₁ term₂ : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, k < n → term₁ k = term₂ k) :
    realSumFrom init term₁ n = realSumFrom init term₂ n := by
  revert h
  induction n with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    rw [realSumFrom_succ, realSumFrom_succ]
    rw [ih (fun k hk => h k (by omega))]
    rw [h n (by omega)]

/-- Primitive-recursive dyadic accumulator starting from the exact integer enclosure
`DyadicIV.fromInt D init` and adding `termIV k` for `k = 0, ..., n - 1`
in left-to-right loop order. -/
def ivSumFrom (D init : ℤ) (termIV : ℕ → DyadicIV) : ℕ → DyadicIV
  | 0 => DyadicIV.fromInt D init
  | n + 1 => DyadicIV.add (ivSumFrom D init termIV n) (termIV n)

theorem ivSumFrom_zero (D init : ℤ) (termIV : ℕ → DyadicIV) :
    ivSumFrom D init termIV 0 = DyadicIV.fromInt D init := rfl

theorem ivSumFrom_succ (D init : ℤ) (termIV : ℕ → DyadicIV) (n : ℕ) :
    ivSumFrom D init termIV (n + 1) =
      DyadicIV.add (ivSumFrom D init termIV n) (termIV n) := rfl

/-- Soundness of the primitive-recursive dyadic accumulator `ivSumFrom` using
`DyadicIV.fromInt_mem` and `DyadicIV.add_mem`. -/
theorem ivSumFrom_mem (D init : ℤ) (termIV : ℕ → DyadicIV) (term : ℕ → ℝ) (n : ℕ)
    (hterm : ∀ k, k < n → DyadicIV.Mem D (termIV k) (term k)) :
    DyadicIV.Mem D (ivSumFrom D init termIV n) (realSumFrom (init : ℝ) term n) := by
  revert hterm
  induction n with
  | zero =>
    intro _
    rw [ivSumFrom_zero, realSumFrom_zero]
    exact DyadicIV.fromInt_mem D init
  | succ n ih =>
    intro hterm
    rw [ivSumFrom_succ, realSumFrom_succ]
    exact DyadicIV.add_mem D _ _ _ _
      (ih (fun k hk => hterm k (by omega)))
      (hterm n (by omega))

/-- Coefficient-weighted real accumulator:
`weightedSumReal init c b n = init + ∑_{k=0}^{n-1} c k * b k`. -/
noncomputable def weightedSumReal (init : ℝ) (c b : ℕ → ℝ) (n : ℕ) : ℝ :=
  realSumFrom init (fun k => c k * b k) n

theorem weightedSumReal_zero (init : ℝ) (c b : ℕ → ℝ) :
    weightedSumReal init c b 0 = init := rfl

theorem weightedSumReal_succ (init : ℝ) (c b : ℕ → ℝ) (n : ℕ) :
    weightedSumReal init c b (n + 1) = weightedSumReal init c b n + c n * b n := rfl

/-- Coefficient-weighted dyadic accumulator starting from `DyadicIV.fromInt D init`
and adding `DyadicIV.mul D (C k) (B k)` for `k = 0, ..., n - 1` in left-to-right loop order. -/
def weightedSumIV (D init : ℤ) (C B : ℕ → DyadicIV) (n : ℕ) : DyadicIV :=
  ivSumFrom D init (fun k => DyadicIV.mul D (C k) (B k)) n

theorem weightedSumIV_zero (D init : ℤ) (C B : ℕ → DyadicIV) :
    weightedSumIV D init C B 0 = DyadicIV.fromInt D init := rfl

theorem weightedSumIV_succ (D init : ℤ) (C B : ℕ → DyadicIV) (n : ℕ) :
    weightedSumIV D init C B (n + 1) =
      DyadicIV.add (weightedSumIV D init C B n) (DyadicIV.mul D (C n) (B n)) := rfl

/-- Soundness of the coefficient-weighted dyadic accumulator `weightedSumIV`
using `ivSumFrom_mem` (`fromInt_mem`, `add_mem`) and `DyadicIV.mul_mem`. -/
theorem weightedSumIV_mem (D : ℤ) (hD : 0 < D) (init : ℤ)
    (C B : ℕ → DyadicIV) (c b : ℕ → ℝ) (n : ℕ)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k))
    (hB : ∀ k, k < n → DyadicIV.Mem D (B k) (b k)) :
    DyadicIV.Mem D (weightedSumIV D init C B n) (weightedSumReal (init : ℝ) c b n) := by
  exact ivSumFrom_mem D init
    (fun k => DyadicIV.mul D (C k) (B k))
    (fun k => c k * b k)
    n
    (fun k hk => DyadicIV.mul_mem D hD (C k) (B k) (c k) (b k) (hC k hk) (hB k hk))

/-- Real coefficient-weighted odd-Chebyshev value sum with negated integer target offset,
accumulated over `k = 0, ..., n - 1` using `DyadicCheb.chebReal`.
Identification with analytic Chebyshev polynomials is not proved or claimed here. -/
noncomputable def oddChebValReal (target : ℤ) (c : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  weightedSumReal (-(target : ℝ)) c (fun k => DyadicCheb.chebReal x (2 * k + 1)) n

/-- Real coefficient-weighted odd-Chebyshev first-derivative sum starting from `0`,
accumulated over `k = 0, ..., n - 1` using `DyadicCheb.chebD1Real`.
No calculus identification with analytic derivatives is proved or claimed here. -/
noncomputable def oddChebD1Real (c : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  weightedSumReal 0 c (fun k => DyadicCheb.chebD1Real x (2 * k + 1)) n

/-- Real coefficient-weighted odd-Chebyshev second-derivative sum starting from `0`,
accumulated over `k = 0, ..., n - 1` using `DyadicCheb.chebD2Real`.
No calculus identification with analytic second derivatives is proved or claimed here. -/
noncomputable def oddChebD2Real (c : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  weightedSumReal 0 c (fun k => DyadicCheb.chebD2Real x (2 * k + 1)) n

theorem oddChebValReal_zero (target : ℤ) (c : ℕ → ℝ) (x : ℝ) :
    oddChebValReal target c x 0 = -(target : ℝ) := rfl

theorem oddChebValReal_succ (target : ℤ) (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    oddChebValReal target c x (n + 1) =
      oddChebValReal target c x n + c n * DyadicCheb.chebReal x (2 * n + 1) := rfl

theorem oddChebValReal_eq_sub_target (target : ℤ) (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    oddChebValReal target c x n =
      weightedSumReal 0 c (fun k => DyadicCheb.chebReal x (2 * k + 1)) n - (target : ℝ) := by
  unfold oddChebValReal weightedSumReal
  rw [realSumFrom_eq_add_zero (-(target : ℝ))]
  ring

theorem oddChebD1Real_zero (c : ℕ → ℝ) (x : ℝ) :
    oddChebD1Real c x 0 = 0 := rfl

theorem oddChebD1Real_succ (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    oddChebD1Real c x (n + 1) =
      oddChebD1Real c x n + c n * DyadicCheb.chebD1Real x (2 * n + 1) := rfl

theorem oddChebD2Real_zero (c : ℕ → ℝ) (x : ℝ) :
    oddChebD2Real c x 0 = 0 := rfl

theorem oddChebD2Real_succ (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    oddChebD2Real c x (n + 1) =
      oddChebD2Real c x n + c n * DyadicCheb.chebD2Real x (2 * n + 1) := rfl

/-- Dyadic accumulator for the odd-Chebyshev value sum starting from
`DyadicIV.fromInt D (-target)`, matching `val` in `eval_F_iv` for `k = 0, ..., n - 1`. -/
def oddChebValIV (D target : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  weightedSumIV D (-target) C (fun k => DyadicCheb.chebIV D X (2 * k + 1)) n

/-- Dyadic accumulator for the odd-Chebyshev first-derivative sum starting from
`DyadicIV.fromInt D 0`, matching `der` in `eval_F_iv` and `eval_J_iv`
for `k = 0, ..., n - 1`. -/
def oddChebD1IV (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  weightedSumIV D 0 C (fun k => DyadicCheb.chebD1IV D X (2 * k + 1)) n

/-- Dyadic accumulator for the odd-Chebyshev second-derivative sum starting from
`DyadicIV.fromInt D 0`, matching `d2` in `eval_J_iv` for `k = 0, ..., n - 1`. -/
def oddChebD2IV (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  weightedSumIV D 0 C (fun k => DyadicCheb.chebD2IV D X (2 * k + 1)) n

theorem oddChebValIV_zero (D target : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) :
    oddChebValIV D target C X 0 = DyadicIV.fromInt D (-target) := rfl

theorem oddChebValIV_succ (D target : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) :
    oddChebValIV D target C X (n + 1) =
      DyadicIV.add (oddChebValIV D target C X n)
        (DyadicIV.mul D (C n) (DyadicCheb.chebIV D X (2 * n + 1))) := rfl

theorem oddChebD1IV_zero (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) :
    oddChebD1IV D C X 0 = DyadicIV.fromInt D 0 := rfl

theorem oddChebD1IV_succ (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) :
    oddChebD1IV D C X (n + 1) =
      DyadicIV.add (oddChebD1IV D C X n)
        (DyadicIV.mul D (C n) (DyadicCheb.chebD1IV D X (2 * n + 1))) := rfl

theorem oddChebD2IV_zero (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) :
    oddChebD2IV D C X 0 = DyadicIV.fromInt D 0 := rfl

theorem oddChebD2IV_succ (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) :
    oddChebD2IV D C X (n + 1) =
      DyadicIV.add (oddChebD2IV D C X n)
        (DyadicIV.mul D (C n) (DyadicCheb.chebD2IV D X (2 * n + 1))) := rfl

/-- Soundness of the dyadic odd-Chebyshev value sum accumulator. -/
theorem oddChebValIV_mem (D : ℤ) (hD : 0 < D) (target : ℤ)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (X : DyadicIV) (x : ℝ) (n : ℕ)
    (hX : DyadicIV.Mem D X x)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (oddChebValIV D target C X n) (oddChebValReal target c x n) := by
  have h := weightedSumIV_mem D hD (-target) C
    (fun k => DyadicCheb.chebIV D X (2 * k + 1))
    c
    (fun k => DyadicCheb.chebReal x (2 * k + 1))
    n hC
    (fun k _ => (DyadicCheb.chebIV_odd_mem D hD X x hX k).1)
  rw [Int.cast_neg] at h
  exact h

/-- Soundness of the dyadic odd-Chebyshev first-derivative sum accumulator. -/
theorem oddChebD1IV_mem (D : ℤ) (hD : 0 < D)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (X : DyadicIV) (x : ℝ) (n : ℕ)
    (hX : DyadicIV.Mem D X x)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (oddChebD1IV D C X n) (oddChebD1Real c x n) := by
  have h0 : ((0 : ℤ) : ℝ) = 0 := by norm_num
  have h := weightedSumIV_mem D hD 0 C
    (fun k => DyadicCheb.chebD1IV D X (2 * k + 1))
    c
    (fun k => DyadicCheb.chebD1Real x (2 * k + 1))
    n hC
    (fun k _ => (DyadicCheb.chebIV_odd_mem D hD X x hX k).2.1)
  rw [h0] at h
  exact h

/-- Soundness of the dyadic odd-Chebyshev second-derivative sum accumulator. -/
theorem oddChebD2IV_mem (D : ℤ) (hD : 0 < D)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (X : DyadicIV) (x : ℝ) (n : ℕ)
    (hX : DyadicIV.Mem D X x)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (oddChebD2IV D C X n) (oddChebD2Real c x n) := by
  have h0 : ((0 : ℤ) : ℝ) = 0 := by norm_num
  have h := weightedSumIV_mem D hD 0 C
    (fun k => DyadicCheb.chebD2IV D X (2 * k + 1))
    c
    (fun k => DyadicCheb.chebD2Real x (2 * k + 1))
    n hC
    (fun k _ => (DyadicCheb.chebIV_odd_mem D hD X x hX k).2.2)
  rw [h0] at h
  exact h

/-- Simultaneous soundness of all three coefficient-weighted odd-Chebyshev dyadic sums
(value with negated target offset, first derivative, and second derivative). -/
theorem oddChebSumsIV_mem_all (D : ℤ) (hD : 0 < D) (target : ℤ)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (X : DyadicIV) (x : ℝ) (n : ℕ)
    (hX : DyadicIV.Mem D X x)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (oddChebValIV D target C X n) (oddChebValReal target c x n) ∧
    DyadicIV.Mem D (oddChebD1IV D C X n) (oddChebD1Real c x n) ∧
    DyadicIV.Mem D (oddChebD2IV D C X n) (oddChebD2Real c x n) :=
  ⟨oddChebValIV_mem D hD target C c X x n hX hC,
   oddChebD1IV_mem D hD C c X x n hX hC,
   oddChebD2IV_mem D hD C c X x n hX hC⟩

/-- Real endpoint value sum at `x = 1` with negated integer target offset:
`-(target : ℝ) + ∑_{k=0}^{n-1} c k`. -/
noncomputable def endpointValReal (target : ℤ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  realSumFrom (-(target : ℝ)) c n

theorem endpointValReal_zero (target : ℤ) (c : ℕ → ℝ) :
    endpointValReal target c 0 = -(target : ℝ) := rfl

theorem endpointValReal_succ (target : ℤ) (c : ℕ → ℝ) (n : ℕ) :
    endpointValReal target c (n + 1) = endpointValReal target c n + c n := rfl

theorem endpointValReal_eq_sub_target (target : ℤ) (c : ℕ → ℝ) (n : ℕ) :
    endpointValReal target c n = realSumFrom 0 c n - (target : ℝ) := by
  unfold endpointValReal
  rw [realSumFrom_eq_add_zero (-(target : ℝ))]
  ring

/-- Dyadic accumulator for the separate endpoint sum at `x = 1`, starting from
`DyadicIV.fromInt D (-target)` and adding `C k` for `k = 0, ..., n - 1`,
matching `end_val` in `eval_F_iv`. -/
def endpointValIV (D target : ℤ) (C : ℕ → DyadicIV) (n : ℕ) : DyadicIV :=
  ivSumFrom D (-target) C n

theorem endpointValIV_zero (D target : ℤ) (C : ℕ → DyadicIV) :
    endpointValIV D target C 0 = DyadicIV.fromInt D (-target) := rfl

theorem endpointValIV_succ (D target : ℤ) (C : ℕ → DyadicIV) (n : ℕ) :
    endpointValIV D target C (n + 1) =
      DyadicIV.add (endpointValIV D target C n) (C n) := rfl

/-- Soundness of the separate endpoint dyadic sum `endpointValIV` with respect to
`endpointValReal`, using `DyadicIV.fromInt_mem` and `DyadicIV.add_mem`. -/
theorem endpointValIV_mem (D target : ℤ) (C : ℕ → DyadicIV) (c : ℕ → ℝ) (n : ℕ)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (endpointValIV D target C n) (endpointValReal target c n) := by
  have h := ivSumFrom_mem D (-target) C c n hC
  rw [Int.cast_neg] at h
  exact h

/-- Algebraic recurrence identity at `x = 1`: `chebReal 1 n = 1` for all `n : ℕ`.
Proved directly from the recurrence in `DyadicCheb` (no calculus). -/
theorem chebReal_at_one (n : ℕ) : DyadicCheb.chebReal 1 n = 1 := by
  have hpair : ∀ m : ℕ,
      DyadicCheb.chebReal 1 m = 1 ∧ DyadicCheb.chebReal 1 (m + 1) = 1 := by
    intro m
    induction m with
    | zero =>
      exact ⟨DyadicCheb.chebReal_zero 1, DyadicCheb.chebReal_one 1⟩
    | succ m ih =>
      have h2 : DyadicCheb.chebReal 1 (m + 2) = 1 := by
        rw [DyadicCheb.chebReal_succ_succ, ih.2, ih.1]
        ring
      exact ⟨ih.2, h2⟩
  exact (hpair n).1

/-- The endpoint sum `endpointValReal` equals the odd-Chebyshev value sum
`oddChebValReal` evaluated at `x = 1`. -/
theorem endpointValReal_eq_oddChebValReal_one (target : ℤ) (c : ℕ → ℝ) (n : ℕ) :
    endpointValReal target c n = oddChebValReal target c 1 n := by
  exact realSumFrom_congr (-(target : ℝ)) c
    (fun k => c k * DyadicCheb.chebReal 1 (2 * k + 1)) n
    (fun k _ => by

      rw [chebReal_at_one]
      ring)

/-- Soundness of the separate endpoint dyadic sum `endpointValIV` as an enclosure for
the odd-Chebyshev value sum evaluated at `x = 1`, matching `end_val` in `eval_F_iv`. -/
theorem endpointValIV_mem_oddChebValReal_one (D target : ℤ)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (n : ℕ)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (endpointValIV D target C n) (oddChebValReal target c 1 n) := by
  rw [← endpointValReal_eq_oddChebValReal_one]
  exact endpointValIV_mem D target C c n hC

end DyadicChebSums

#print axioms DyadicChebSums.realSumFrom
#print axioms DyadicChebSums.realSumFrom_zero
#print axioms DyadicChebSums.realSumFrom_succ
#print axioms DyadicChebSums.realSumFrom_eq_add_zero
#print axioms DyadicChebSums.realSumFrom_congr
#print axioms DyadicChebSums.ivSumFrom
#print axioms DyadicChebSums.ivSumFrom_zero
#print axioms DyadicChebSums.ivSumFrom_succ
#print axioms DyadicChebSums.ivSumFrom_mem
#print axioms DyadicChebSums.weightedSumReal
#print axioms DyadicChebSums.weightedSumReal_zero
#print axioms DyadicChebSums.weightedSumReal_succ
#print axioms DyadicChebSums.weightedSumIV
#print axioms DyadicChebSums.weightedSumIV_zero
#print axioms DyadicChebSums.weightedSumIV_succ
#print axioms DyadicChebSums.weightedSumIV_mem
#print axioms DyadicChebSums.oddChebValReal
#print axioms DyadicChebSums.oddChebD1Real
#print axioms DyadicChebSums.oddChebD2Real
#print axioms DyadicChebSums.oddChebValReal_zero
#print axioms DyadicChebSums.oddChebValReal_succ
#print axioms DyadicChebSums.oddChebValReal_eq_sub_target
#print axioms DyadicChebSums.oddChebD1Real_zero
#print axioms DyadicChebSums.oddChebD1Real_succ
#print axioms DyadicChebSums.oddChebD2Real_zero
#print axioms DyadicChebSums.oddChebD2Real_succ
#print axioms DyadicChebSums.oddChebValIV
#print axioms DyadicChebSums.oddChebD1IV
#print axioms DyadicChebSums.oddChebD2IV
#print axioms DyadicChebSums.oddChebValIV_zero
#print axioms DyadicChebSums.oddChebValIV_succ
#print axioms DyadicChebSums.oddChebD1IV_zero
#print axioms DyadicChebSums.oddChebD1IV_succ
#print axioms DyadicChebSums.oddChebD2IV_zero
#print axioms DyadicChebSums.oddChebD2IV_succ
#print axioms DyadicChebSums.oddChebValIV_mem
#print axioms DyadicChebSums.oddChebD1IV_mem
#print axioms DyadicChebSums.oddChebD2IV_mem
#print axioms DyadicChebSums.oddChebSumsIV_mem_all
#print axioms DyadicChebSums.endpointValReal
#print axioms DyadicChebSums.endpointValReal_zero
#print axioms DyadicChebSums.endpointValReal_succ
#print axioms DyadicChebSums.endpointValReal_eq_sub_target
#print axioms DyadicChebSums.endpointValIV
#print axioms DyadicChebSums.endpointValIV_zero
#print axioms DyadicChebSums.endpointValIV_succ
#print axioms DyadicChebSums.endpointValIV_mem
#print axioms DyadicChebSums.chebReal_at_one
#print axioms DyadicChebSums.endpointValReal_eq_oddChebValReal_one
#print axioms DyadicChebSums.endpointValIV_mem_oddChebValReal_one


namespace Paper46System

/-- Row index type for the 33-component paper-46 system:
- `Sum.inl (Sum.inl i)` (`i : Fin 16`): contact value rows `0..15`,
- `Sum.inl (Sum.inr ())`: endpoint row `16` (`Q`),
- `Sum.inr i` (`i : Fin 16`): interior stationarity rows `17..32` (`Q + 1 + i`). -/
abbrev RowIdx : Type := (Fin 16 ⊕ Unit) ⊕ Fin 16

/-- Column / variable index type for the 33-variable paper-46 system:
- `Sum.inl j` (`j : Fin 16`): interior abscissa variables `0..15`,
- `Sum.inr k` (`k : Fin 17`): odd-Chebyshev coefficient variables `16..32` (`Q + k`). -/
abbrev ColIdx : Type := Fin 16 ⊕ Fin 17

/-- Integer contact target for interior abscissa `i : Fin 16`:
`1` for even indices (`i.val % 2 = 0`) and `0` for odd indices. -/
def contactTarget (i : Fin 16) : ℤ :=
  if i.val % 2 = 0 then 1 else 0

/-- Integer target at the right endpoint `x = 1`. -/
def endpointTarget : ℤ := 1

private theorem dite_of_pos {p : Prop} [h : Decidable p] {α : Type}
    {t : p → α} {e : ¬ p → α} (hp : p) :
    dite p t e = t hp := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_of_pos {p : Prop} [h : Decidable p] {α : Type}
    {t e : α} (hp : p) :
    (if p then t else e) = t := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_of_neg {p : Prop} [h : Decidable p] {α : Type}
    {t e : α} (hnp : ¬ p) :
    (if p then t else e) = e := by
  cases h with
  | isTrue hp => exact False.elim (hnp hp)
  | isFalse _ => rfl

private theorem mem_ite (p : Prop) [h : Decidable p] (D : ℤ)
    (u v : DyadicIV) (x y : ℝ)
    (ht : p → DyadicIV.Mem D u x)
    (hf : ¬ p → DyadicIV.Mem D v y) :
    DyadicIV.Mem D (if p then u else v) (if p then x else y) := by
  cases h with
  | isTrue hp => exact ht hp
  | isFalse hnp => exact hf hnp

private theorem fromInt_zero_mem (D : ℤ) :
    DyadicIV.Mem D (DyadicIV.fromInt D 0) (0 : ℝ) := by
  have h0 : ((0 : ℤ) : ℝ) = 0 := by norm_num
  have h := DyadicIV.fromInt_mem D 0
  rw [h0] at h
  exact h

private theorem fromInt_one_mem (D : ℤ) :
    DyadicIV.Mem D (DyadicIV.fromInt D 1) (1 : ℝ) := by
  have h1 : ((1 : ℤ) : ℝ) = 1 := by norm_num
  have h := DyadicIV.fromInt_mem D 1
  rw [h1] at h
  exact h

theorem contactTarget_of_even (i : Fin 16) (h : i.val % 2 = 0) :
    contactTarget i = 1 := by
  unfold contactTarget
  exact ite_of_pos h

theorem contactTarget_of_odd (i : Fin 16) (h : i.val % 2 ≠ 0) :
    contactTarget i = 0 := by
  unfold contactTarget
  exact ite_of_neg h

/-- Total extension of the 17 real odd-Chebyshev coefficients to `ℕ → ℝ`,
padded by `0` outside `Fin 17`. -/
noncomputable def coeffRealExt (c : Fin 17 → ℝ) (k : ℕ) : ℝ :=
  if hk : k < 17 then c ⟨k, hk⟩ else 0

/-- Total extension of the 17 dyadic odd-Chebyshev coefficients to `ℕ → DyadicIV`,
padded by `DyadicIV.fromInt D 0` outside `Fin 17`. -/
def coeffIVExt (D : ℤ) (C : Fin 17 → DyadicIV) (k : ℕ) : DyadicIV :=
  if hk : k < 17 then C ⟨k, hk⟩ else DyadicIV.fromInt D 0

theorem coeffRealExt_of_lt (c : Fin 17 → ℝ) {k : ℕ} (hk : k < 17) :
    coeffRealExt c k = c ⟨k, hk⟩ := by
  unfold coeffRealExt
  exact dite_of_pos hk

theorem coeffIVExt_of_lt (D : ℤ) (C : Fin 17 → DyadicIV) {k : ℕ} (hk : k < 17) :
    coeffIVExt D C k = C ⟨k, hk⟩ := by
  unfold coeffIVExt
  exact dite_of_pos hk

theorem coeffIVExt_mem (D : ℤ) (C : Fin 17 → DyadicIV) (c : Fin 17 → ℝ)
    (hC : ∀ k : Fin 17, DyadicIV.Mem D (C k) (c k)) :
    ∀ k, k < 17 → DyadicIV.Mem D (coeffIVExt D C k) (coeffRealExt c k) := by
  intro k hk
  rw [coeffIVExt_of_lt D C hk, coeffRealExt_of_lt c hk]
  exact hC ⟨k, hk⟩

/-- Real residual vector for paper 46, defined explicitly via the recurrence-based
weighted sums in `DyadicChebSums`:
- contact values at `x i` with target `contactTarget i`,
- endpoint value at `1` with target `endpointTarget`,
- interior stationarity at `x i` via `oddChebD1Real`.
No identification with analytic Chebyshev polynomials or derivatives is claimed here. -/
noncomputable def residualReal (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (r : RowIdx) : ℝ :=
  match r with
  | Sum.inl (Sum.inl i) =>
      DyadicChebSums.oddChebValReal (contactTarget i) (coeffRealExt c) (x i) 17
  | Sum.inl (Sum.inr _) =>
      DyadicChebSums.oddChebValReal endpointTarget (coeffRealExt c) 1 17
  | Sum.inr i =>
      DyadicChebSums.oddChebD1Real (coeffRealExt c) (x i) 17

/-- Dyadic interval residual vector matching `eval_F_iv` operation-for-operation:
- contact values via `oddChebValIV`,
- endpoint value via the separate accumulator `endpointValIV`,
- interior stationarity via `oddChebD1IV`. -/
def residualIV (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (r : RowIdx) : DyadicIV :=
  match r with
  | Sum.inl (Sum.inl i) =>
      DyadicChebSums.oddChebValIV D (contactTarget i) (coeffIVExt D C) (X i) 17
  | Sum.inl (Sum.inr _) =>
      DyadicChebSums.endpointValIV D endpointTarget (coeffIVExt D C) 17
  | Sum.inr i =>
      DyadicChebSums.oddChebD1IV D (coeffIVExt D C) (X i) 17

theorem residualReal_contact (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (i : Fin 16) :
    residualReal x c (Sum.inl (Sum.inl i)) =
      DyadicChebSums.oddChebValReal (contactTarget i) (coeffRealExt c) (x i) 17 := rfl

theorem residualReal_endpoint (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (u : Unit) :
    residualReal x c (Sum.inl (Sum.inr u)) =
      DyadicChebSums.oddChebValReal endpointTarget (coeffRealExt c) 1 17 := rfl

theorem residualReal_stationarity (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (i : Fin 16) :
    residualReal x c (Sum.inr i) =
      DyadicChebSums.oddChebD1Real (coeffRealExt c) (x i) 17 := rfl

theorem residualReal_endpoint_eq_endpointValReal (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (u : Unit) :
    residualReal x c (Sum.inl (Sum.inr u)) =
      DyadicChebSums.endpointValReal endpointTarget (coeffRealExt c) 17 := by
  rw [residualReal_endpoint]
  exact (DyadicChebSums.endpointValReal_eq_oddChebValReal_one endpointTarget (coeffRealExt c) 17).symm

theorem residualIV_contact (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV) (i : Fin 16) :
    residualIV D X C (Sum.inl (Sum.inl i)) =
      DyadicChebSums.oddChebValIV D (contactTarget i) (coeffIVExt D C) (X i) 17 := rfl

theorem residualIV_endpoint (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV) (u : Unit) :
    residualIV D X C (Sum.inl (Sum.inr u)) =
      DyadicChebSums.endpointValIV D endpointTarget (coeffIVExt D C) 17 := rfl

theorem residualIV_stationarity (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV) (i : Fin 16) :
    residualIV D X C (Sum.inr i) =
      DyadicChebSums.oddChebD1IV D (coeffIVExt D C) (X i) 17 := rfl

/-- Entrywise dyadic enclosure for every component of the residual vector under `0 < D`
and entrywise enclosure of all 16 abscissae and 17 coefficients. -/
theorem residualIV_mem (D : ℤ) (hD : 0 < D)
    (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (hX : ∀ i : Fin 16, DyadicIV.Mem D (X i) (x i))
    (hC : ∀ k : Fin 17, DyadicIV.Mem D (C k) (c k))
    (r : RowIdx) :
    DyadicIV.Mem D (residualIV D X C r) (residualReal x c r) := by
  have hCext : ∀ k, k < 17 → DyadicIV.Mem D (coeffIVExt D C k) (coeffRealExt c k) :=
    coeffIVExt_mem D C c hC
  cases r with
  | inl r1 =>
    cases r1 with
    | inl i =>
      rw [residualIV_contact, residualReal_contact]
      exact DyadicChebSums.oddChebValIV_mem D hD (contactTarget i)
        (coeffIVExt D C) (coeffRealExt c) (X i) (x i) 17 (hX i) hCext
    | inr _ =>
      rw [residualIV_endpoint, residualReal_endpoint]
      exact DyadicChebSums.endpointValIV_mem_oddChebValReal_one D endpointTarget
        (coeffIVExt D C) (coeffRealExt c) 17 hCext
  | inr i =>
    rw [residualIV_stationarity, residualReal_stationarity]
    exact DyadicChebSums.oddChebD1IV_mem D hD
      (coeffIVExt D C) (coeffRealExt c) (X i) (x i) 17 (hX i) hCext

/-- Real formal Jacobian entries for paper 46, defined explicitly via the recurrence
evaluations in `DyadicCheb` and weighted sums in `DyadicChebSums`.
Equality with an analytic Fréchet derivative of `residualReal` is neither assumed
nor proved here. -/
noncomputable def jacobianReal (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (r : RowIdx) (col : ColIdx) : ℝ :=
  match r, col with
  | Sum.inl (Sum.inl i), Sum.inl j =>
      if i = j then DyadicChebSums.oddChebD1Real (coeffRealExt c) (x i) 17 else 0
  | Sum.inl (Sum.inl i), Sum.inr k =>
      DyadicCheb.chebReal (x i) (2 * k.val + 1)
  | Sum.inl (Sum.inr _), Sum.inl _ =>
      0
  | Sum.inl (Sum.inr _), Sum.inr k =>
      DyadicCheb.chebReal 1 (2 * k.val + 1)
  | Sum.inr i, Sum.inl j =>
      if i = j then DyadicChebSums.oddChebD2Real (coeffRealExt c) (x i) 17 else 0
  | Sum.inr i, Sum.inr k =>
      DyadicCheb.chebD1Real (x i) (2 * k.val + 1)

/-- Dyadic interval formal Jacobian entries matching `eval_J_iv` operation-for-operation. -/
def jacobianIV (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (r : RowIdx) (col : ColIdx) : DyadicIV :=
  match r, col with
  | Sum.inl (Sum.inl i), Sum.inl j =>
      if i = j then DyadicChebSums.oddChebD1IV D (coeffIVExt D C) (X i) 17 else DyadicIV.fromInt D 0
  | Sum.inl (Sum.inl i), Sum.inr k =>
      DyadicCheb.chebIV D (X i) (2 * k.val + 1)
  | Sum.inl (Sum.inr _), Sum.inl _ =>
      DyadicIV.fromInt D 0
  | Sum.inl (Sum.inr _), Sum.inr _ =>
      DyadicIV.fromInt D 1
  | Sum.inr i, Sum.inl j =>
      if i = j then DyadicChebSums.oddChebD2IV D (coeffIVExt D C) (X i) 17 else DyadicIV.fromInt D 0
  | Sum.inr i, Sum.inr k =>
      DyadicCheb.chebD1IV D (X i) (2 * k.val + 1)

theorem jacobianReal_contact_abscissa (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (i j : Fin 16) :
    jacobianReal x c (Sum.inl (Sum.inl i)) (Sum.inl j) =
      if i = j then DyadicChebSums.oddChebD1Real (coeffRealExt c) (x i) 17 else 0 := rfl

theorem jacobianReal_contact_coeff (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (i : Fin 16) (k : Fin 17) :
    jacobianReal x c (Sum.inl (Sum.inl i)) (Sum.inr k) =
      DyadicCheb.chebReal (x i) (2 * k.val + 1) := rfl

theorem jacobianReal_endpoint_abscissa (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (u : Unit) (j : Fin 16) :
    jacobianReal x c (Sum.inl (Sum.inr u)) (Sum.inl j) = 0 := rfl

theorem jacobianReal_endpoint_coeff (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (u : Unit) (k : Fin 17) :
    jacobianReal x c (Sum.inl (Sum.inr u)) (Sum.inr k) =
      DyadicCheb.chebReal 1 (2 * k.val + 1) := rfl

theorem jacobianReal_endpoint_coeff_eq_one (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (u : Unit) (k : Fin 17) :
    jacobianReal x c (Sum.inl (Sum.inr u)) (Sum.inr k) = 1 := by
  rw [jacobianReal_endpoint_coeff]
  exact DyadicChebSums.chebReal_at_one (2 * k.val + 1)

theorem jacobianReal_stationarity_abscissa (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (i j : Fin 16) :
    jacobianReal x c (Sum.inr i) (Sum.inl j) =
      if i = j then DyadicChebSums.oddChebD2Real (coeffRealExt c) (x i) 17 else 0 := rfl

theorem jacobianReal_stationarity_coeff (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (i : Fin 16) (k : Fin 17) :
    jacobianReal x c (Sum.inr i) (Sum.inr k) =
      DyadicCheb.chebD1Real (x i) (2 * k.val + 1) := rfl

theorem jacobianIV_contact_abscissa (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (i j : Fin 16) :
    jacobianIV D X C (Sum.inl (Sum.inl i)) (Sum.inl j) =
      if i = j then DyadicChebSums.oddChebD1IV D (coeffIVExt D C) (X i) 17 else DyadicIV.fromInt D 0 := rfl

theorem jacobianIV_contact_coeff (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (i : Fin 16) (k : Fin 17) :
    jacobianIV D X C (Sum.inl (Sum.inl i)) (Sum.inr k) =
      DyadicCheb.chebIV D (X i) (2 * k.val + 1) := rfl

theorem jacobianIV_endpoint_abscissa (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (u : Unit) (j : Fin 16) :
    jacobianIV D X C (Sum.inl (Sum.inr u)) (Sum.inl j) = DyadicIV.fromInt D 0 := rfl

theorem jacobianIV_endpoint_coeff (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (u : Unit) (k : Fin 17) :
    jacobianIV D X C (Sum.inl (Sum.inr u)) (Sum.inr k) = DyadicIV.fromInt D 1 := rfl

theorem jacobianIV_stationarity_abscissa (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (i j : Fin 16) :
    jacobianIV D X C (Sum.inr i) (Sum.inl j) =
      if i = j then DyadicChebSums.oddChebD2IV D (coeffIVExt D C) (X i) 17 else DyadicIV.fromInt D 0 := rfl

theorem jacobianIV_stationarity_coeff (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (i : Fin 16) (k : Fin 17) :
    jacobianIV D X C (Sum.inr i) (Sum.inr k) =
      DyadicCheb.chebD1IV D (X i) (2 * k.val + 1) := rfl

/-- Entrywise dyadic enclosure for every entry of the formal Jacobian under `0 < D`
and entrywise enclosure of all 16 abscissae and 17 coefficients. -/
theorem jacobianIV_mem (D : ℤ) (hD : 0 < D)
    (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (hX : ∀ i : Fin 16, DyadicIV.Mem D (X i) (x i))
    (hC : ∀ k : Fin 17, DyadicIV.Mem D (C k) (c k))
    (r : RowIdx) (col : ColIdx) :
    DyadicIV.Mem D (jacobianIV D X C r col) (jacobianReal x c r col) := by
  have hCext : ∀ k, k < 17 → DyadicIV.Mem D (coeffIVExt D C k) (coeffRealExt c k) :=
    coeffIVExt_mem D C c hC
  cases r with
  | inl r1 =>
    cases r1 with
    | inl i =>
      cases col with
      | inl j =>
        rw [jacobianIV_contact_abscissa, jacobianReal_contact_abscissa]
        exact mem_ite (i = j) D _ _ _ _
          (fun _ => DyadicChebSums.oddChebD1IV_mem D hD
            (coeffIVExt D C) (coeffRealExt c) (X i) (x i) 17 (hX i) hCext)
          (fun _ => fromInt_zero_mem D)
      | inr k =>
        rw [jacobianIV_contact_coeff, jacobianReal_contact_coeff]
        exact (DyadicCheb.chebIV_odd_mem D hD (X i) (x i) (hX i) k.val).1
    | inr _ =>
      cases col with
      | inl _ =>
        rw [jacobianIV_endpoint_abscissa, jacobianReal_endpoint_abscissa]
        exact fromInt_zero_mem D
      | inr k =>
        rw [jacobianIV_endpoint_coeff, jacobianReal_endpoint_coeff, DyadicChebSums.chebReal_at_one]
        exact fromInt_one_mem D
  | inr i =>
    cases col with
    | inl j =>
      rw [jacobianIV_stationarity_abscissa, jacobianReal_stationarity_abscissa]
      exact mem_ite (i = j) D _ _ _ _
        (fun _ => DyadicChebSums.oddChebD2IV_mem D hD
          (coeffIVExt D C) (coeffRealExt c) (X i) (x i) 17 (hX i) hCext)
        (fun _ => fromInt_zero_mem D)
    | inr k =>
      rw [jacobianIV_stationarity_coeff, jacobianReal_stationarity_coeff]
      exact (DyadicCheb.chebIV_odd_mem D hD (X i) (x i) (hX i) k.val).2.1

/-- Combined-vector real residual wrapper matching the single-vector `z` layout (`ColIdx → ℝ`). -/
noncomputable def evalFReal (z : ColIdx → ℝ) (r : RowIdx) : ℝ :=
  residualReal (fun i => z (Sum.inl i)) (fun k => z (Sum.inr k)) r

/-- Combined-vector dyadic residual wrapper matching `eval_F_iv(z_iv)`. -/
def evalFIV (D : ℤ) (Z : ColIdx → DyadicIV) (r : RowIdx) : DyadicIV :=
  residualIV D (fun i => Z (Sum.inl i)) (fun k => Z (Sum.inr k)) r

/-- Combined-vector real formal Jacobian wrapper matching the single-vector `z` layout.
Equality with an analytic derivative is neither assumed nor proved here. -/
noncomputable def evalJReal (z : ColIdx → ℝ) (r : RowIdx) (col : ColIdx) : ℝ :=
  jacobianReal (fun i => z (Sum.inl i)) (fun k => z (Sum.inr k)) r col

/-- Combined-vector dyadic formal Jacobian wrapper matching `eval_J_iv(Z_iv)`. -/
def evalJIV (D : ℤ) (Z : ColIdx → DyadicIV) (r : RowIdx) (col : ColIdx) : DyadicIV :=
  jacobianIV D (fun i => Z (Sum.inl i)) (fun k => Z (Sum.inr k)) r col

/-- Entrywise residual enclosure for the combined-vector interface `evalFIV` / `evalFReal`. -/
theorem evalFIV_mem (D : ℤ) (hD : 0 < D)
    (Z : ColIdx → DyadicIV) (z : ColIdx → ℝ)
    (hZ : ∀ col : ColIdx, DyadicIV.Mem D (Z col) (z col))
    (r : RowIdx) :
    DyadicIV.Mem D (evalFIV D Z r) (evalFReal z r) :=
  residualIV_mem D hD
    (fun i => Z (Sum.inl i)) (fun k => Z (Sum.inr k))
    (fun i => z (Sum.inl i)) (fun k => z (Sum.inr k))
    (fun i => hZ (Sum.inl i)) (fun k => hZ (Sum.inr k)) r

/-- Entrywise formal Jacobian enclosure for the combined-vector interface `evalJIV` / `evalJReal`. -/
theorem evalJIV_mem (D : ℤ) (hD : 0 < D)
    (Z : ColIdx → DyadicIV) (z : ColIdx → ℝ)
    (hZ : ∀ col : ColIdx, DyadicIV.Mem D (Z col) (z col))
    (r : RowIdx) (col : ColIdx) :
    DyadicIV.Mem D (evalJIV D Z r col) (evalJReal z r col) :=
  jacobianIV_mem D hD
    (fun i => Z (Sum.inl i)) (fun k => Z (Sum.inr k))
    (fun i => z (Sum.inl i)) (fun k => z (Sum.inr k))
    (fun i => hZ (Sum.inl i)) (fun k => hZ (Sum.inr k)) r col

end Paper46System

#print axioms Paper46System.RowIdx
#print axioms Paper46System.ColIdx
#print axioms Paper46System.contactTarget
#print axioms Paper46System.endpointTarget
#print axioms Paper46System.contactTarget_of_even
#print axioms Paper46System.contactTarget_of_odd
#print axioms Paper46System.coeffRealExt
#print axioms Paper46System.coeffIVExt
#print axioms Paper46System.coeffRealExt_of_lt
#print axioms Paper46System.coeffIVExt_of_lt
#print axioms Paper46System.coeffIVExt_mem
#print axioms Paper46System.residualReal
#print axioms Paper46System.residualIV
#print axioms Paper46System.residualReal_contact
#print axioms Paper46System.residualReal_endpoint
#print axioms Paper46System.residualReal_stationarity
#print axioms Paper46System.residualReal_endpoint_eq_endpointValReal
#print axioms Paper46System.residualIV_contact
#print axioms Paper46System.residualIV_endpoint
#print axioms Paper46System.residualIV_stationarity
#print axioms Paper46System.residualIV_mem
#print axioms Paper46System.jacobianReal
#print axioms Paper46System.jacobianIV
#print axioms Paper46System.jacobianReal_contact_abscissa
#print axioms Paper46System.jacobianReal_contact_coeff
#print axioms Paper46System.jacobianReal_endpoint_abscissa
#print axioms Paper46System.jacobianReal_endpoint_coeff
#print axioms Paper46System.jacobianReal_endpoint_coeff_eq_one
#print axioms Paper46System.jacobianReal_stationarity_abscissa
#print axioms Paper46System.jacobianReal_stationarity_coeff
#print axioms Paper46System.jacobianIV_contact_abscissa
#print axioms Paper46System.jacobianIV_contact_coeff
#print axioms Paper46System.jacobianIV_endpoint_abscissa
#print axioms Paper46System.jacobianIV_endpoint_coeff
#print axioms Paper46System.jacobianIV_stationarity_abscissa
#print axioms Paper46System.jacobianIV_stationarity_coeff
#print axioms Paper46System.jacobianIV_mem
#print axioms Paper46System.evalFReal
#print axioms Paper46System.evalFIV
#print axioms Paper46System.evalJReal
#print axioms Paper46System.evalJIV
#print axioms Paper46System.evalFIV_mem
#print axioms Paper46System.evalJIV_mem


namespace Paper46Deriv

/-! ### Elementary `HasDerivAt` combinators on `ℝ` -/

/-- Transport `HasDerivAt` across an equality of derivative values. -/
theorem hasDerivAt_congr_deriv {f : ℝ → ℝ} {f₁' f₂' x : ℝ}
    (hf : HasDerivAt f f₁' x) (h : f₁' = f₂') :
    HasDerivAt f f₂' x := by
  rw [← h]
  exact hf

/-- Transport `HasDerivAt` across pointwise equality of functions on `ℝ`. -/
theorem hasDerivAt_congr_fun {f g : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ t, f t = g t) :
    HasDerivAt g f' x := by
  have hEq : f = g := funext hfg
  rw [← hEq]
  exact hf

/-- Constant real function derivative. -/
theorem hasDerivAt_const_real (c x : ℝ) :
    HasDerivAt (fun _ : ℝ => c) 0 x :=
  hasDerivAt_const _ _

/-- Identity real function derivative. -/
theorem hasDerivAt_id_real (x : ℝ) :
    HasDerivAt (fun t : ℝ => t) 1 x :=
  hasDerivAt_id x

/-- Sum rule for real-valued functions on `ℝ`. -/
theorem hasDerivAt_add_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x :=
  hf.add hg

/-- Difference rule for real-valued functions on `ℝ`. -/
theorem hasDerivAt_sub_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x :=
  hf.sub hg

/-- Product rule for real-valued functions on `ℝ`. -/
theorem hasDerivAt_mul_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  have h := hf.mul hg
  exact hasDerivAt_congr_deriv h (by ring)

/-- Constant left-scaling rule for real-valued functions on `ℝ`. -/
theorem hasDerivAt_const_mul_real (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  have hmul : HasDerivAt (fun t => c * f t) (0 * f x + c * f') x :=
    hasDerivAt_mul_real (hasDerivAt_const_real c x) hf
  exact hasDerivAt_congr_deriv hmul (by ring)

/-- Affine map derivative `d/ds (a + s * b) = b`. -/
theorem hasDerivAt_affine_real (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a + s * b) b t := by
  have ha : HasDerivAt (fun _ : ℝ => a) 0 t := hasDerivAt_const_real a t
  have hs : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id_real t
  have hb : HasDerivAt (fun _ : ℝ => b) 0 t := hasDerivAt_const_real b t
  have hmul : HasDerivAt (fun s : ℝ => s * b) (1 * b + t * 0) t :=
    hasDerivAt_mul_real hs hb
  have hsb : HasDerivAt (fun s : ℝ => s * b) b t :=
    hasDerivAt_congr_deriv hmul (by ring)
  have hadd : HasDerivAt (fun s : ℝ => a + s * b) (0 + b) t :=
    hasDerivAt_add_real ha hsb
  exact hasDerivAt_congr_deriv hadd (by ring)

/-! ### Derivatives of `DyadicCheb.chebReal` and `DyadicCheb.chebD1Real` from their recurrences -/

/-- Simultaneous induction proving the chain-rule derivative of `chebReal (u s) n`
and `chebReal (u s) (n + 1)` directly from `chebReal` and `chebD1Real` recurrences. -/
theorem hasDerivAt_chebReal_comp_pair {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicCheb.chebReal (u s) n)
      (DyadicCheb.chebD1Real (u t) n * u') t ∧
    HasDerivAt (fun s => DyadicCheb.chebReal (u s) (n + 1))
      (DyadicCheb.chebD1Real (u t) (n + 1) * u') t := by
  induction n with
  | zero =>
    constructor
    · have h0 : HasDerivAt (fun s => DyadicCheb.chebReal (u s) 0)
          (DyadicCheb.chebD1Real (u t) 0 * u') t :=
        hasDerivAt_congr_deriv
          (hasDerivAt_congr_fun (hasDerivAt_const_real 1 t)
            (fun s => (DyadicCheb.chebReal_zero (u s)).symm))
          (by rw [DyadicCheb.chebD1Real_zero]; ring)
      exact h0
    · have h1 : HasDerivAt (fun s => DyadicCheb.chebReal (u s) 1)
          (DyadicCheb.chebD1Real (u t) 1 * u') t :=
        hasDerivAt_congr_deriv
          (hasDerivAt_congr_fun hu (fun s => (DyadicCheb.chebReal_one (u s)).symm))
          (by rw [DyadicCheb.chebD1Real_one]; ring)
      exact h1
  | succ n ih =>
    have ⟨h0, h1⟩ := ih
    have h2u : HasDerivAt (fun s => 2 * u s) (2 * u') t :=
      hasDerivAt_const_mul_real 2 hu
    have hprod :
        HasDerivAt (fun s => (2 * u s) * DyadicCheb.chebReal (u s) (n + 1))
          ((2 * u') * DyadicCheb.chebReal (u t) (n + 1) +
            (2 * u t) * (DyadicCheb.chebD1Real (u t) (n + 1) * u')) t :=
      hasDerivAt_mul_real h2u h1
    have hsub :
        HasDerivAt
          (fun s => (2 * u s) * DyadicCheb.chebReal (u s) (n + 1) - DyadicCheb.chebReal (u s) n)
          (((2 * u') * DyadicCheb.chebReal (u t) (n + 1) +
            (2 * u t) * (DyadicCheb.chebD1Real (u t) (n + 1) * u')) -
            DyadicCheb.chebD1Real (u t) n * u') t :=
      hasDerivAt_sub_real hprod h0
    have h2 :
        HasDerivAt (fun s => DyadicCheb.chebReal (u s) (n + 2))
          (DyadicCheb.chebD1Real (u t) (n + 2) * u') t := by
      have hfun :=
        hasDerivAt_congr_fun hsub (fun s => (DyadicCheb.chebReal_succ_succ (u s) n).symm)
      exact hasDerivAt_congr_deriv hfun (by rw [DyadicCheb.chebD1Real_succ_succ]; ring)
    exact ⟨h1, h2⟩

/-- Composable derivative of `s ↦ chebReal (u s) n` for any `HasDerivAt u u' t` and degree `n`. -/
theorem hasDerivAt_chebReal_comp {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicCheb.chebReal (u s) n)
      (DyadicCheb.chebD1Real (u t) n * u') t :=
  (hasDerivAt_chebReal_comp_pair hu n).1

/-- Exact derivative of `DyadicCheb.chebReal · n` equals `DyadicCheb.chebD1Real · n`
for every real argument `x` and degree `n`. -/
theorem hasDerivAt_chebReal (x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => DyadicCheb.chebReal t n) (DyadicCheb.chebD1Real x n) x := by
  have h : HasDerivAt (fun t => DyadicCheb.chebReal t n) (DyadicCheb.chebD1Real x n * 1) x :=
    hasDerivAt_chebReal_comp (hasDerivAt_id_real x) n
  exact hasDerivAt_congr_deriv h (by ring)

/-- Simultaneous induction proving the chain-rule derivative of `chebD1Real (u s) n`
and `chebD1Real (u s) (n + 1)` directly from `chebD1Real` and `chebD2Real` recurrences. -/
theorem hasDerivAt_chebD1Real_comp_pair {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) n)
      (DyadicCheb.chebD2Real (u t) n * u') t ∧
    HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) (n + 1))
      (DyadicCheb.chebD2Real (u t) (n + 1) * u') t := by
  induction n with
  | zero =>
    constructor
    · have h0 : HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) 0)
          (DyadicCheb.chebD2Real (u t) 0 * u') t :=
        hasDerivAt_congr_deriv
          (hasDerivAt_congr_fun (hasDerivAt_const_real 0 t)
            (fun s => (DyadicCheb.chebD1Real_zero (u s)).symm))
          (by rw [DyadicCheb.chebD2Real_zero]; ring)
      exact h0
    · have h1 : HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) 1)
          (DyadicCheb.chebD2Real (u t) 1 * u') t :=
        hasDerivAt_congr_deriv
          (hasDerivAt_congr_fun (hasDerivAt_const_real 1 t)
            (fun s => (DyadicCheb.chebD1Real_one (u s)).symm))
          (by rw [DyadicCheb.chebD2Real_one]; ring)
      exact h1
  | succ n ih =>
    have ⟨h0, h1⟩ := ih
    have ht1 :
        HasDerivAt (fun s => DyadicCheb.chebReal (u s) (n + 1))
          (DyadicCheb.chebD1Real (u t) (n + 1) * u') t :=
      hasDerivAt_chebReal_comp hu (n + 1)
    have h2t1 :
        HasDerivAt (fun s => 2 * DyadicCheb.chebReal (u s) (n + 1))
          (2 * (DyadicCheb.chebD1Real (u t) (n + 1) * u')) t :=
      hasDerivAt_const_mul_real 2 ht1
    have h2u : HasDerivAt (fun s => 2 * u s) (2 * u') t :=
      hasDerivAt_const_mul_real 2 hu
    have hprod :
        HasDerivAt (fun s => (2 * u s) * DyadicCheb.chebD1Real (u s) (n + 1))
          ((2 * u') * DyadicCheb.chebD1Real (u t) (n + 1) +
            (2 * u t) * (DyadicCheb.chebD2Real (u t) (n + 1) * u')) t :=
      hasDerivAt_mul_real h2u h1
    have hadd :
        HasDerivAt
          (fun s =>
            2 * DyadicCheb.chebReal (u s) (n + 1) +
              (2 * u s) * DyadicCheb.chebD1Real (u s) (n + 1))
          (2 * (DyadicCheb.chebD1Real (u t) (n + 1) * u') +
            ((2 * u') * DyadicCheb.chebD1Real (u t) (n + 1) +
              (2 * u t) * (DyadicCheb.chebD2Real (u t) (n + 1) * u'))) t :=
      hasDerivAt_add_real h2t1 hprod
    have hsub :
        HasDerivAt
          (fun s =>
            (2 * DyadicCheb.chebReal (u s) (n + 1) +
              (2 * u s) * DyadicCheb.chebD1Real (u s) (n + 1)) -
              DyadicCheb.chebD1Real (u s) n)
          ((2 * (DyadicCheb.chebD1Real (u t) (n + 1) * u') +
            ((2 * u') * DyadicCheb.chebD1Real (u t) (n + 1) +
              (2 * u t) * (DyadicCheb.chebD2Real (u t) (n + 1) * u'))) -
            DyadicCheb.chebD2Real (u t) n * u') t :=
      hasDerivAt_sub_real hadd h0
    have h2 :
        HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) (n + 2))
          (DyadicCheb.chebD2Real (u t) (n + 2) * u') t := by
      have hfun :=
        hasDerivAt_congr_fun hsub (fun s => (DyadicCheb.chebD1Real_succ_succ (u s) n).symm)
      exact hasDerivAt_congr_deriv hfun (by rw [DyadicCheb.chebD2Real_succ_succ]; ring)
    exact ⟨h1, h2⟩

/-- Composable derivative of `s ↦ chebD1Real (u s) n` for any `HasDerivAt u u' t` and degree `n`. -/
theorem hasDerivAt_chebD1Real_comp {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) n)
      (DyadicCheb.chebD2Real (u t) n * u') t :=
  (hasDerivAt_chebD1Real_comp_pair hu n).1

/-- Exact derivative of `DyadicCheb.chebD1Real · n` equals `DyadicCheb.chebD2Real · n`
for every real argument `x` and degree `n`. -/
theorem hasDerivAt_chebD1Real (x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => DyadicCheb.chebD1Real t n) (DyadicCheb.chebD2Real x n) x := by
  have h : HasDerivAt (fun t => DyadicCheb.chebD1Real t n) (DyadicCheb.chebD2Real x n * 1) x :=
    hasDerivAt_chebD1Real_comp (hasDerivAt_id_real x) n
  exact hasDerivAt_congr_deriv h (by ring)

/-! ### Accumulator and odd-Chebyshev sum derivatives -/

/-- Right-factoring a constant scalar out of a zero-initialized `realSumFrom`. -/
theorem realSumFrom_mul_right (term : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    DyadicChebSums.realSumFrom 0 (fun k => term k * a) n =
      DyadicChebSums.realSumFrom 0 term n * a := by
  induction n with
  | zero =>
    rw [DyadicChebSums.realSumFrom_zero, DyadicChebSums.realSumFrom_zero]
    ring
  | succ n ih =>
    rw [DyadicChebSums.realSumFrom_succ, DyadicChebSums.realSumFrom_succ, ih]
    ring

/-- Additivity of a zero-initialized `realSumFrom`. -/
theorem realSumFrom_add (term₁ term₂ : ℕ → ℝ) (n : ℕ) :
    DyadicChebSums.realSumFrom 0 (fun k => term₁ k + term₂ k) n =
      DyadicChebSums.realSumFrom 0 term₁ n + DyadicChebSums.realSumFrom 0 term₂ n := by
  induction n with
  | zero =>
    rw [DyadicChebSums.realSumFrom_zero, DyadicChebSums.realSumFrom_zero,
      DyadicChebSums.realSumFrom_zero]
    ring
  | succ n ih =>
    rw [DyadicChebSums.realSumFrom_succ, DyadicChebSums.realSumFrom_succ,
      DyadicChebSums.realSumFrom_succ, ih]
    ring

/-- A zero-initialized `realSumFrom` whose active summands vanish equals `0`. -/
theorem realSumFrom_zero_of_all_zero (term : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, k < n → term k = 0) :
    DyadicChebSums.realSumFrom 0 term n = 0 := by
  revert h
  induction n with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    rw [DyadicChebSums.realSumFrom_succ, ih (fun k hk => h k (by omega)), h n (by omega)]
    ring

/-- Single-index selection for a zero-initialized `realSumFrom` without unfolding `n`. -/
theorem realSumFrom_single (k₀ : ℕ) (term : ℕ → ℝ) (n : ℕ) (hk₀ : k₀ < n) :
    DyadicChebSums.realSumFrom 0 (fun k => if k = k₀ then term k else 0) n = term k₀ := by
  revert hk₀
  induction n with
  | zero =>
    intro hk₀
    omega
  | succ n ih =>
    intro hk₀
    rw [DyadicChebSums.realSumFrom_succ]
    by_cases h : n = k₀
    · have hprev :
          DyadicChebSums.realSumFrom 0 (fun k => if k = k₀ then term k else 0) n = 0 :=
        realSumFrom_zero_of_all_zero _ n (fun k hk => by
          have hne : k ≠ k₀ := by omega
          exact ite_eq_right hne)
      rw [hprev, ite_eq_left h, h]
      ring
    · have hlt : k₀ < n := by omega
      rw [ih hlt, ite_eq_right h]
      ring

/-- Termwise differentiation of `DyadicChebSums.realSumFrom` by induction on `n`. -/
theorem hasDerivAt_realSumFrom (init : ℝ) (term : ℕ → ℝ → ℝ) (dterm : ℕ → ℝ) (x : ℝ) (n : ℕ)
    (hterm : ∀ k, k < n → HasDerivAt (fun t => term k t) (dterm k) x) :
    HasDerivAt (fun t => DyadicChebSums.realSumFrom init (fun k => term k t) n)
      (DyadicChebSums.realSumFrom 0 dterm n) x := by
  revert hterm
  induction n with
  | zero =>
    intro _
    exact hasDerivAt_const_real init x
  | succ n ih =>
    intro hterm
    have hprev :
        HasDerivAt (fun t => DyadicChebSums.realSumFrom init (fun k => term k t) n)
          (DyadicChebSums.realSumFrom 0 dterm n) x :=
      ih (fun k hk => hterm k (by omega))
    have hlast : HasDerivAt (fun t => term n t) (dterm n) x :=
      hterm n (by omega)
    exact hasDerivAt_add_real hprev hlast

/-- Termwise differentiation of `DyadicChebSums.weightedSumReal` at fixed coefficients. -/
theorem hasDerivAt_weightedSumReal (init : ℝ) (c : ℕ → ℝ) (b : ℕ → ℝ → ℝ) (db : ℕ → ℝ)
    (x : ℝ) (n : ℕ)
    (hb : ∀ k, k < n → HasDerivAt (fun t => b k t) (db k) x) :
    HasDerivAt (fun t => DyadicChebSums.weightedSumReal init c (fun k => b k t) n)
      (DyadicChebSums.weightedSumReal 0 c db n) x :=
  hasDerivAt_realSumFrom init (fun k t => c k * b k t) (fun k => c k * db k) x n
    (fun k hk => hasDerivAt_const_mul_real (c k) (hb k hk))

/-- Product-rule differentiation of `DyadicChebSums.weightedSumReal` when both
coefficients and basis values depend differentiably on a scalar parameter. -/
theorem hasDerivAt_weightedSumReal_both (init : ℝ)
    (c : ℕ → ℝ → ℝ) (dc : ℕ → ℝ) (b : ℕ → ℝ → ℝ) (db : ℕ → ℝ)
    (t : ℝ) (n : ℕ)
    (hc : ∀ k, k < n → HasDerivAt (fun s => c k s) (dc k) t)
    (hb : ∀ k, k < n → HasDerivAt (fun s => b k s) (db k) t) :
    HasDerivAt
      (fun s => DyadicChebSums.weightedSumReal init (fun k => c k s) (fun k => b k s) n)
      (DyadicChebSums.weightedSumReal 0 dc (fun k => b k t) n +
        DyadicChebSums.weightedSumReal 0 (fun k => c k t) db n) t := by
  have h :=
    hasDerivAt_realSumFrom init
      (fun k s => c k s * b k s)
      (fun k => dc k * b k t + c k t * db k)
      t n
      (fun k hk => hasDerivAt_mul_real (hc k hk) (hb k hk))
  have hderiv :
      DyadicChebSums.realSumFrom 0 (fun k => dc k * b k t + c k t * db k) n =
      DyadicChebSums.weightedSumReal 0 dc (fun k => b k t) n +
        DyadicChebSums.weightedSumReal 0 (fun k => c k t) db n := by
    unfold DyadicChebSums.weightedSumReal
    exact realSumFrom_add (fun k => dc k * b k t) (fun k => c k t * db k) n
  exact hasDerivAt_congr_deriv h hderiv

/-- Composable derivative of `oddChebValReal` at fixed coefficients along a curve `u`. -/
theorem hasDerivAt_oddChebValReal_comp (target : ℤ) (c : ℕ → ℝ)
    {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicChebSums.oddChebValReal target c (u s) n)
      (DyadicChebSums.oddChebD1Real c (u t) n * u') t := by
  have h :=
    hasDerivAt_weightedSumReal (-(target : ℝ)) c
      (fun k s => DyadicCheb.chebReal (u s) (2 * k + 1))
      (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u')
      t n
      (fun k _ => hasDerivAt_chebReal_comp hu (2 * k + 1))
  have hderiv :
      DyadicChebSums.weightedSumReal 0 c
        (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u') n =
      DyadicChebSums.oddChebD1Real c (u t) n * u' := by
    unfold DyadicChebSums.oddChebD1Real DyadicChebSums.weightedSumReal
    rw [← realSumFrom_mul_right (fun k => c k * DyadicCheb.chebD1Real (u t) (2 * k + 1)) u' n]
    exact DyadicChebSums.realSumFrom_congr 0 _ _ n (fun k _ => by ring)
  exact hasDerivAt_congr_deriv h hderiv

/-- Exact derivative of `DyadicChebSums.oddChebValReal` at fixed coefficients equals
`DyadicChebSums.oddChebD1Real` for every `target`, `c`, `x`, and `n`. -/
theorem hasDerivAt_oddChebValReal (target : ℤ) (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => DyadicChebSums.oddChebValReal target c t n)
      (DyadicChebSums.oddChebD1Real c x n) x := by
  have h :
      HasDerivAt (fun t => DyadicChebSums.oddChebValReal target c t n)
        (DyadicChebSums.oddChebD1Real c x n * 1) x :=
    hasDerivAt_oddChebValReal_comp target c (hasDerivAt_id_real x) n
  exact hasDerivAt_congr_deriv h (by ring)

/-- Composable derivative of `oddChebD1Real` at fixed coefficients along a curve `u`. -/
theorem hasDerivAt_oddChebD1Real_comp (c : ℕ → ℝ)
    {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicChebSums.oddChebD1Real c (u s) n)
      (DyadicChebSums.oddChebD2Real c (u t) n * u') t := by
  have h :=
    hasDerivAt_weightedSumReal 0 c
      (fun k s => DyadicCheb.chebD1Real (u s) (2 * k + 1))
      (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u')
      t n
      (fun k _ => hasDerivAt_chebD1Real_comp hu (2 * k + 1))
  have hderiv :
      DyadicChebSums.weightedSumReal 0 c
        (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u') n =
      DyadicChebSums.oddChebD2Real c (u t) n * u' := by
    unfold DyadicChebSums.oddChebD2Real DyadicChebSums.weightedSumReal
    rw [← realSumFrom_mul_right (fun k => c k * DyadicCheb.chebD2Real (u t) (2 * k + 1)) u' n]
    exact DyadicChebSums.realSumFrom_congr 0 _ _ n (fun k _ => by ring)
  exact hasDerivAt_congr_deriv h hderiv

/-- Exact derivative of `DyadicChebSums.oddChebD1Real` at fixed coefficients equals
`DyadicChebSums.oddChebD2Real` for every `c`, `x`, and `n`. -/
theorem hasDerivAt_oddChebD1Real (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => DyadicChebSums.oddChebD1Real c t n)
      (DyadicChebSums.oddChebD2Real c x n) x := by
  have h :
      HasDerivAt (fun t => DyadicChebSums.oddChebD1Real c t n)
        (DyadicChebSums.oddChebD2Real c x n * 1) x :=
    hasDerivAt_oddChebD1Real_comp c (hasDerivAt_id_real x) n
  exact hasDerivAt_congr_deriv h (by ring)

/-- Joint derivative of `oddChebValReal` when both coefficients and evaluation point vary. -/
theorem hasDerivAt_oddChebValReal_both (target : ℤ)
    (c : ℕ → ℝ → ℝ) (dc : ℕ → ℝ) {u : ℝ → ℝ} {u' t : ℝ} (n : ℕ)
    (hc : ∀ k, k < n → HasDerivAt (fun s => c k s) (dc k) t)
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => DyadicChebSums.oddChebValReal target (fun k => c k s) (u s) n)
      (DyadicChebSums.weightedSumReal 0 dc
          (fun k => DyadicCheb.chebReal (u t) (2 * k + 1)) n +
        DyadicChebSums.oddChebD1Real (fun k => c k t) (u t) n * u') t := by
  have h :
      HasDerivAt (fun s => DyadicChebSums.oddChebValReal target (fun k => c k s) (u s) n)
        (DyadicChebSums.weightedSumReal 0 dc
            (fun k => DyadicCheb.chebReal (u t) (2 * k + 1)) n +
          DyadicChebSums.weightedSumReal 0 (fun k => c k t)
            (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u') n) t :=
    hasDerivAt_weightedSumReal_both (-(target : ℝ)) c dc
      (fun k s => DyadicCheb.chebReal (u s) (2 * k + 1))
      (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u')
      t n hc (fun k _ => hasDerivAt_chebReal_comp hu (2 * k + 1))
  have hsecond :
      DyadicChebSums.weightedSumReal 0 (fun k => c k t)
        (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u') n =
      DyadicChebSums.oddChebD1Real (fun k => c k t) (u t) n * u' := by
    unfold DyadicChebSums.oddChebD1Real DyadicChebSums.weightedSumReal
    rw [← realSumFrom_mul_right
      (fun k => c k t * DyadicCheb.chebD1Real (u t) (2 * k + 1)) u' n]
    exact DyadicChebSums.realSumFrom_congr 0 _ _ n (fun k _ => by ring)
  exact hasDerivAt_congr_deriv h (by rw [hsecond])

/-- Joint derivative of `oddChebD1Real` when both coefficients and evaluation point vary. -/
theorem hasDerivAt_oddChebD1Real_both
    (c : ℕ → ℝ → ℝ) (dc : ℕ → ℝ) {u : ℝ → ℝ} {u' t : ℝ} (n : ℕ)
    (hc : ∀ k, k < n → HasDerivAt (fun s => c k s) (dc k) t)
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => DyadicChebSums.oddChebD1Real (fun k => c k s) (u s) n)
      (DyadicChebSums.weightedSumReal 0 dc
          (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1)) n +
        DyadicChebSums.oddChebD2Real (fun k => c k t) (u t) n * u') t := by
  have h :
      HasDerivAt (fun s => DyadicChebSums.oddChebD1Real (fun k => c k s) (u s) n)
        (DyadicChebSums.weightedSumReal 0 dc
            (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1)) n +
          DyadicChebSums.weightedSumReal 0 (fun k => c k t)
            (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u') n) t :=
    hasDerivAt_weightedSumReal_both 0 c dc
      (fun k s => DyadicCheb.chebD1Real (u s) (2 * k + 1))
      (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u')
      t n hc (fun k _ => hasDerivAt_chebD1Real_comp hu (2 * k + 1))
  have hsecond :
      DyadicChebSums.weightedSumReal 0 (fun k => c k t)
        (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u') n =
      DyadicChebSums.oddChebD2Real (fun k => c k t) (u t) n * u' := by
    unfold DyadicChebSums.oddChebD2Real DyadicChebSums.weightedSumReal
    rw [← realSumFrom_mul_right
      (fun k => c k t * DyadicCheb.chebD2Real (u t) (2 * k + 1)) u' n]
    exact DyadicChebSums.realSumFrom_congr 0 _ _ n (fun k _ => by ring)
  exact hasDerivAt_congr_deriv h (by rw [hsecond])

/-! ### Directional and partial derivatives of `Paper46System.evalFReal` vs `Paper46System.evalJReal` -/

/-- Standard basis direction in the 33-variable space `Paper46System.ColIdx → ℝ`. -/
noncomputable def basisDir (col₀ col : Paper46System.ColIdx) : ℝ :=
  if col = col₀ then 1 else 0

/-- Linear ray `t ↦ z + t • v` in `Paper46System.ColIdx → ℝ`. -/
noncomputable def rayVec (z v : Paper46System.ColIdx → ℝ) (t : ℝ)
    (col : Paper46System.ColIdx) : ℝ :=
  z col + t * v col

/-- Single-coordinate replacement `col₀ ↦ t` in `Paper46System.ColIdx → ℝ`. -/
def updateCol (z : Paper46System.ColIdx → ℝ) (col₀ : Paper46System.ColIdx) (t : ℝ)
    (col : Paper46System.ColIdx) : ℝ :=
  if col = col₀ then t else z col

/-- Row `r` of the formal Jacobian-vector product `evalJReal z · v`, summed over
the 16 abscissa columns and 17 coefficient columns via `DyadicChebSums.realSumFrom`. -/
noncomputable def jacobianVecProd (z v : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) : ℝ :=
  DyadicChebSums.realSumFrom 0
    (fun j =>
      if hj : j < 16 then
        Paper46System.evalJReal z r (Sum.inl ⟨j, hj⟩) * v (Sum.inl ⟨j, hj⟩)
      else 0) 16 +
  DyadicChebSums.realSumFrom 0
    (fun k =>
      if hk : k < 17 then
        Paper46System.evalJReal z r (Sum.inr ⟨k, hk⟩) * v (Sum.inr ⟨k, hk⟩)
      else 0) 17

theorem evalJReal_contact_abscissa (z : Paper46System.ColIdx → ℝ) (i j : Fin 16) :
    Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inl j) =
      if i = j then
        DyadicChebSums.oddChebD1Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17
      else 0 := rfl

theorem evalJReal_contact_coeff (z : Paper46System.ColIdx → ℝ) (i : Fin 16) (k : Fin 17) :
    Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inr k) =
      DyadicCheb.chebReal (z (Sum.inl i)) (2 * k.val + 1) := rfl

theorem evalJReal_endpoint_abscissa (z : Paper46System.ColIdx → ℝ) (u : Unit) (j : Fin 16) :
    Paper46System.evalJReal z (Sum.inl (Sum.inr u)) (Sum.inl j) = 0 := rfl

theorem evalJReal_endpoint_coeff (z : Paper46System.ColIdx → ℝ) (u : Unit) (k : Fin 17) :
    Paper46System.evalJReal z (Sum.inl (Sum.inr u)) (Sum.inr k) =
      DyadicCheb.chebReal 1 (2 * k.val + 1) := rfl

theorem evalJReal_stationarity_abscissa (z : Paper46System.ColIdx → ℝ) (i j : Fin 16) :
    Paper46System.evalJReal z (Sum.inr i) (Sum.inl j) =
      if i = j then
        DyadicChebSums.oddChebD2Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17
      else 0 := rfl

theorem evalJReal_stationarity_coeff (z : Paper46System.ColIdx → ℝ) (i : Fin 16) (k : Fin 17) :
    Paper46System.evalJReal z (Sum.inr i) (Sum.inr k) =
      DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k.val + 1) := rfl

theorem rayVec_zero (z v : Paper46System.ColIdx → ℝ) :
    rayVec z v 0 = z := by
  funext col
  unfold rayVec
  ring

theorem updateCol_self (z : Paper46System.ColIdx → ℝ) (col₀ : Paper46System.ColIdx) :
    updateCol z col₀ (z col₀) = z := by
  funext col
  unfold updateCol
  by_cases h : col = col₀
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]

/-- Evaluating `jacobianVecProd` on a basis direction extracts the corresponding
column entry of `Paper46System.evalJReal` without unfolding `16` or `17`. -/
theorem jacobianVecProd_basisDir (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (col : Paper46System.ColIdx) :
    jacobianVecProd z (basisDir col) r = Paper46System.evalJReal z r col := by
  unfold jacobianVecProd
  cases col with
  | inl j₀ =>
    have h1 :
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if hj : j < 16 then
              Paper46System.evalJReal z r (Sum.inl ⟨j, hj⟩) *
                basisDir (Sum.inl j₀) (Sum.inl ⟨j, hj⟩)
            else 0) 16 =
        Paper46System.evalJReal z r (Sum.inl j₀) := by
      have hcongr :
          DyadicChebSums.realSumFrom 0
            (fun j =>
              if hj : j < 16 then
                Paper46System.evalJReal z r (Sum.inl ⟨j, hj⟩) *
                  basisDir (Sum.inl j₀) (Sum.inl ⟨j, hj⟩)
              else 0) 16 =
          DyadicChebSums.realSumFrom 0
            (fun j =>
              if j = j₀.val then Paper46System.evalJReal z r (Sum.inl j₀) else 0) 16 := by
        apply DyadicChebSums.realSumFrom_congr
        intro j hj
        rw [dite_eq_left hj]
        unfold basisDir
        by_cases h : j = j₀.val
        · have heq : (⟨j, hj⟩ : Fin 16) = j₀ := Fin.ext h
          have hsum : (Sum.inl ⟨j, hj⟩ : Paper46System.ColIdx) = Sum.inl j₀ := by rw [heq]
          rw [ite_eq_left hsum, ite_eq_left h, heq]
          ring
        · have hne : (Sum.inl ⟨j, hj⟩ : Paper46System.ColIdx) ≠ Sum.inl j₀ := by
            intro hsum
            have hfin : (⟨j, hj⟩ : Fin 16) = j₀ := Sum.inl.inj hsum
            exact h (congrArg Fin.val hfin)
          rw [ite_eq_right hne, ite_eq_right h]
          ring
      rw [hcongr]
      exact realSumFrom_single j₀.val
        (fun _ => Paper46System.evalJReal z r (Sum.inl j₀)) 16 j₀.isLt
    have h2 :
        DyadicChebSums.realSumFrom 0
          (fun k =>
            if hk : k < 17 then
              Paper46System.evalJReal z r (Sum.inr ⟨k, hk⟩) *
                basisDir (Sum.inl j₀) (Sum.inr ⟨k, hk⟩)
            else 0) 17 = 0 := by
      apply realSumFrom_zero_of_all_zero
      intro k hk
      rw [dite_eq_left hk]
      unfold basisDir
      have hne : (Sum.inr ⟨k, hk⟩ : Paper46System.ColIdx) ≠ Sum.inl j₀ := by
        intro hsum
        cases hsum
      rw [ite_eq_right hne]
      ring
    rw [h1, h2]
    ring
  | inr k₀ =>
    have h1 :
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if hj : j < 16 then
              Paper46System.evalJReal z r (Sum.inl ⟨j, hj⟩) *
                basisDir (Sum.inr k₀) (Sum.inl ⟨j, hj⟩)
            else 0) 16 = 0 := by
      apply realSumFrom_zero_of_all_zero
      intro j hj
      rw [dite_eq_left hj]
      unfold basisDir
      have hne : (Sum.inl ⟨j, hj⟩ : Paper46System.ColIdx) ≠ Sum.inr k₀ := by
        intro hsum
        cases hsum
      rw [ite_eq_right hne]
      ring
    have h2 :
        DyadicChebSums.realSumFrom 0
          (fun k =>
            if hk : k < 17 then
              Paper46System.evalJReal z r (Sum.inr ⟨k, hk⟩) *
                basisDir (Sum.inr k₀) (Sum.inr ⟨k, hk⟩)
            else 0) 17 =
        Paper46System.evalJReal z r (Sum.inr k₀) := by
      have hcongr :
          DyadicChebSums.realSumFrom 0
            (fun k =>
              if hk : k < 17 then
                Paper46System.evalJReal z r (Sum.inr ⟨k, hk⟩) *
                  basisDir (Sum.inr k₀) (Sum.inr ⟨k, hk⟩)
              else 0) 17 =
          DyadicChebSums.realSumFrom 0
            (fun k =>
              if k = k₀.val then Paper46System.evalJReal z r (Sum.inr k₀) else 0) 17 := by
        apply DyadicChebSums.realSumFrom_congr
        intro k hk
        rw [dite_eq_left hk]
        unfold basisDir
        by_cases h : k = k₀.val
        · have heq : (⟨k, hk⟩ : Fin 17) = k₀ := Fin.ext h
          have hsum : (Sum.inr ⟨k, hk⟩ : Paper46System.ColIdx) = Sum.inr k₀ := by rw [heq]
          rw [ite_eq_left hsum, ite_eq_left h, heq]
          ring
        · have hne : (Sum.inr ⟨k, hk⟩ : Paper46System.ColIdx) ≠ Sum.inr k₀ := by
            intro hsum
            have hfin : (⟨k, hk⟩ : Fin 17) = k₀ := Sum.inr.inj hsum
            exact h (congrArg Fin.val hfin)
          rw [ite_eq_right hne, ite_eq_right h]
          ring
      rw [hcongr]
      exact realSumFrom_single k₀.val
        (fun _ => Paper46System.evalJReal z r (Sum.inr k₀)) 17 k₀.isLt
    rw [h1, h2]
    ring

/-- Simplified contact-row formula for `jacobianVecProd`. -/
theorem jacobianVecProd_contact (z v : Paper46System.ColIdx → ℝ) (i : Fin 16) :
    jacobianVecProd z v (Sum.inl (Sum.inl i)) =
      DyadicChebSums.oddChebD1Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
          v (Sum.inl i) +
        DyadicChebSums.weightedSumReal 0
          (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
          (fun k => DyadicCheb.chebReal (z (Sum.inl i)) (2 * k + 1)) 17 := by
  unfold jacobianVecProd
  have h1 :
      DyadicChebSums.realSumFrom 0
        (fun j =>
          if hj : j < 16 then
            Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inl ⟨j, hj⟩) *
              v (Sum.inl ⟨j, hj⟩)
          else 0) 16 =
      DyadicChebSums.oddChebD1Real
        (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
        v (Sum.inl i) := by
    have hcongr :
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if hj : j < 16 then
              Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inl ⟨j, hj⟩) *
                v (Sum.inl ⟨j, hj⟩)
            else 0) 16 =
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if j = i.val then
              DyadicChebSums.oddChebD1Real
                (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
                v (Sum.inl i)
            else 0) 16 := by
      apply DyadicChebSums.realSumFrom_congr
      intro j hj
      rw [dite_eq_left hj, evalJReal_contact_abscissa]
      by_cases h : j = i.val
      · have heq : i = ⟨j, hj⟩ := Fin.ext h.symm
        rw [ite_eq_left heq, ite_eq_left h, ← heq]
      · have hne : i ≠ ⟨j, hj⟩ := fun heq => h (congrArg Fin.val heq).symm
        rw [ite_eq_right hne, ite_eq_right h]
        ring
    rw [hcongr]
    exact realSumFrom_single i.val
      (fun _ =>
        DyadicChebSums.oddChebD1Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
          v (Sum.inl i)) 16 i.isLt
  have h2 :
      DyadicChebSums.realSumFrom 0
        (fun k =>
          if hk : k < 17 then
            Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inr ⟨k, hk⟩) *
              v (Sum.inr ⟨k, hk⟩)
          else 0) 17 =
      DyadicChebSums.weightedSumReal 0
        (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
        (fun k => DyadicCheb.chebReal (z (Sum.inl i)) (2 * k + 1)) 17 := by
    unfold DyadicChebSums.weightedSumReal
    apply DyadicChebSums.realSumFrom_congr
    intro k hk
    rw [dite_eq_left hk, Paper46System.coeffRealExt_of_lt (fun m => v (Sum.inr m)) hk,
      evalJReal_contact_coeff]
    change DyadicCheb.chebReal (z (Sum.inl i)) (2 * k + 1) * v (Sum.inr ⟨k, hk⟩) =
      v (Sum.inr ⟨k, hk⟩) * DyadicCheb.chebReal (z (Sum.inl i)) (2 * k + 1)
    ring
  rw [h1, h2]

/-- Simplified endpoint-row formula for `jacobianVecProd`. -/
theorem jacobianVecProd_endpoint (z v : Paper46System.ColIdx → ℝ) (u : Unit) :
    jacobianVecProd z v (Sum.inl (Sum.inr u)) =
      DyadicChebSums.weightedSumReal 0
        (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
        (fun k => DyadicCheb.chebReal 1 (2 * k + 1)) 17 := by
  unfold jacobianVecProd
  have h1 :
      DyadicChebSums.realSumFrom 0
        (fun j =>
          if hj : j < 16 then
            Paper46System.evalJReal z (Sum.inl (Sum.inr u)) (Sum.inl ⟨j, hj⟩) *
              v (Sum.inl ⟨j, hj⟩)
          else 0) 16 = 0 := by
    apply realSumFrom_zero_of_all_zero
    intro j hj
    rw [dite_eq_left hj, evalJReal_endpoint_abscissa]
    ring
  have h2 :
      DyadicChebSums.realSumFrom 0
        (fun k =>
          if hk : k < 17 then
            Paper46System.evalJReal z (Sum.inl (Sum.inr u)) (Sum.inr ⟨k, hk⟩) *
              v (Sum.inr ⟨k, hk⟩)
          else 0) 17 =
      DyadicChebSums.weightedSumReal 0
        (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
        (fun k => DyadicCheb.chebReal 1 (2 * k + 1)) 17 := by
    unfold DyadicChebSums.weightedSumReal
    apply DyadicChebSums.realSumFrom_congr
    intro k hk
    rw [dite_eq_left hk, Paper46System.coeffRealExt_of_lt (fun m => v (Sum.inr m)) hk,
      evalJReal_endpoint_coeff]
    change DyadicCheb.chebReal 1 (2 * k + 1) * v (Sum.inr ⟨k, hk⟩) =
      v (Sum.inr ⟨k, hk⟩) * DyadicCheb.chebReal 1 (2 * k + 1)
    ring
  rw [h1, h2]
  ring

/-- Simplified stationarity-row formula for `jacobianVecProd`. -/
theorem jacobianVecProd_stationarity (z v : Paper46System.ColIdx → ℝ) (i : Fin 16) :
    jacobianVecProd z v (Sum.inr i) =
      DyadicChebSums.oddChebD2Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
          v (Sum.inl i) +
        DyadicChebSums.weightedSumReal 0
          (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
          (fun k => DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k + 1)) 17 := by
  unfold jacobianVecProd
  have h1 :
      DyadicChebSums.realSumFrom 0
        (fun j =>
          if hj : j < 16 then
            Paper46System.evalJReal z (Sum.inr i) (Sum.inl ⟨j, hj⟩) *
              v (Sum.inl ⟨j, hj⟩)
          else 0) 16 =
      DyadicChebSums.oddChebD2Real
        (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
        v (Sum.inl i) := by
    have hcongr :
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if hj : j < 16 then
              Paper46System.evalJReal z (Sum.inr i) (Sum.inl ⟨j, hj⟩) *
                v (Sum.inl ⟨j, hj⟩)
            else 0) 16 =
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if j = i.val then
              DyadicChebSums.oddChebD2Real
                (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
                v (Sum.inl i)
            else 0) 16 := by
      apply DyadicChebSums.realSumFrom_congr
      intro j hj
      rw [dite_eq_left hj, evalJReal_stationarity_abscissa]
      by_cases h : j = i.val
      · have heq : i = ⟨j, hj⟩ := Fin.ext h.symm
        rw [ite_eq_left heq, ite_eq_left h, ← heq]
      · have hne : i ≠ ⟨j, hj⟩ := fun heq => h (congrArg Fin.val heq).symm
        rw [ite_eq_right hne, ite_eq_right h]
        ring
    rw [hcongr]
    exact realSumFrom_single i.val
      (fun _ =>
        DyadicChebSums.oddChebD2Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
          v (Sum.inl i)) 16 i.isLt
  have h2 :
      DyadicChebSums.realSumFrom 0
        (fun k =>
          if hk : k < 17 then
            Paper46System.evalJReal z (Sum.inr i) (Sum.inr ⟨k, hk⟩) *
              v (Sum.inr ⟨k, hk⟩)
          else 0) 17 =
      DyadicChebSums.weightedSumReal 0
        (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
        (fun k => DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k + 1)) 17 := by
    unfold DyadicChebSums.weightedSumReal
    apply DyadicChebSums.realSumFrom_congr
    intro k hk
    rw [dite_eq_left hk, Paper46System.coeffRealExt_of_lt (fun m => v (Sum.inr m)) hk,
      evalJReal_stationarity_coeff]
    change DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k + 1) * v (Sum.inr ⟨k, hk⟩) =
      v (Sum.inr ⟨k, hk⟩) * DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k + 1)
    ring
  rw [h1, h2]

/-- Chain-rule derivative of `Paper46System.evalFReal` along any coordinatewise
differentiable curve `γ : ℝ → ColIdx → ℝ`, equal to the Jacobian-vector product
`jacobianVecProd (γ t) v r`. -/
theorem hasDerivAt_evalFReal_curve
    (γ : ℝ → Paper46System.ColIdx → ℝ) (v : Paper46System.ColIdx → ℝ)
    (t : ℝ) (r : Paper46System.RowIdx)
    (hγ : ∀ col : Paper46System.ColIdx, HasDerivAt (fun s => γ s col) (v col) t) :
    HasDerivAt (fun s => Paper46System.evalFReal (γ s) r)
      (jacobianVecProd (γ t) v r) t := by
  have hcoeff :
      ∀ k, k < 17 →
        HasDerivAt
          (fun s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
          (Paper46System.coeffRealExt (fun m => v (Sum.inr m)) k) t := by
    intro k hk
    have hbase : HasDerivAt (fun s => γ s (Sum.inr ⟨k, hk⟩)) (v (Sum.inr ⟨k, hk⟩)) t :=
      hγ (Sum.inr ⟨k, hk⟩)
    have hfun :
        HasDerivAt (fun s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
          (v (Sum.inr ⟨k, hk⟩)) t :=
      hasDerivAt_congr_fun hbase
        (fun s => (Paper46System.coeffRealExt_of_lt (fun m => γ s (Sum.inr m)) hk).symm)
    exact hasDerivAt_congr_deriv hfun
      (Paper46System.coeffRealExt_of_lt (fun m => v (Sum.inr m)) hk).symm
  cases r with
  | inl r1 =>
    cases r1 with
    | inl i =>
      have h :
          HasDerivAt (fun s => Paper46System.evalFReal (γ s) (Sum.inl (Sum.inl i)))
            (DyadicChebSums.weightedSumReal 0
                (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
                (fun k => DyadicCheb.chebReal (γ t (Sum.inl i)) (2 * k + 1)) 17 +
              DyadicChebSums.oddChebD1Real
                (Paper46System.coeffRealExt (fun m => γ t (Sum.inr m)))
                (γ t (Sum.inl i)) 17 * v (Sum.inl i)) t :=
        hasDerivAt_oddChebValReal_both (Paper46System.contactTarget i)
          (fun k s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
          (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
          17 hcoeff (hγ (Sum.inl i))
      exact hasDerivAt_congr_deriv h (by rw [jacobianVecProd_contact]; ring)
    | inr u =>
      have h :
          HasDerivAt (fun s => Paper46System.evalFReal (γ s) (Sum.inl (Sum.inr u)))
            (DyadicChebSums.weightedSumReal 0
                (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
                (fun k => DyadicCheb.chebReal 1 (2 * k + 1)) 17 +
              DyadicChebSums.oddChebD1Real
                (Paper46System.coeffRealExt (fun m => γ t (Sum.inr m)))
                1 17 * 0) t :=
        hasDerivAt_oddChebValReal_both Paper46System.endpointTarget
          (fun k s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
          (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
          17 hcoeff (hasDerivAt_const_real 1 t)
      exact hasDerivAt_congr_deriv h (by rw [jacobianVecProd_endpoint]; ring)
  | inr i =>
    have h :
        HasDerivAt (fun s => Paper46System.evalFReal (γ s) (Sum.inr i))
          (DyadicChebSums.weightedSumReal 0
              (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
              (fun k => DyadicCheb.chebD1Real (γ t (Sum.inl i)) (2 * k + 1)) 17 +
            DyadicChebSums.oddChebD2Real
              (Paper46System.coeffRealExt (fun m => γ t (Sum.inr m)))
              (γ t (Sum.inl i)) 17 * v (Sum.inl i)) t :=
      hasDerivAt_oddChebD1Real_both
        (fun k s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
        (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
        17 hcoeff (hγ (Sum.inl i))
    exact hasDerivAt_congr_deriv h (by rw [jacobianVecProd_stationarity]; ring)

/-- Directional derivative of `Paper46System.evalFReal` at any parameter `t` along
the ray `s ↦ z + s • v`. -/
theorem hasDerivAt_evalFReal_ray_at (z v : Paper46System.ColIdx → ℝ)
    (t : ℝ) (r : Paper46System.RowIdx) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z v s) r)
      (jacobianVecProd (rayVec z v t) v r) t :=
  hasDerivAt_evalFReal_curve (rayVec z v) v t r
    (fun col => hasDerivAt_affine_real (z col) (v col) t)

/-- Directional derivative of `Paper46System.evalFReal` at `t = 0` along any direction `v`. -/
theorem hasDerivAt_evalFReal_ray (z v : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z v s) r)
      (jacobianVecProd z v r) 0 :=
  hasDerivAt_congr_deriv
    (hasDerivAt_evalFReal_ray_at z v 0 r)
    (by rw [rayVec_zero])

/-- Directional derivative of `Paper46System.evalFReal` along any coordinate column
`col : ColIdx` equals the corresponding column entry `Paper46System.evalJReal z r col`. -/
theorem hasDerivAt_evalFReal_col_ray (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (col : Paper46System.ColIdx) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z (basisDir col) s) r)
      (Paper46System.evalJReal z r col) 0 :=
  hasDerivAt_congr_deriv
    (hasDerivAt_evalFReal_ray z (basisDir col) r)
    (jacobianVecProd_basisDir z r col)

/-- Abscissa directional derivative of `Paper46System.evalFReal` along column `Sum.inl j`
equals the corresponding column entry `Paper46System.evalJReal z r (Sum.inl j)`. -/
theorem hasDerivAt_evalFReal_abscissa_ray (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (j : Fin 16) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z (basisDir (Sum.inl j)) s) r)
      (Paper46System.evalJReal z r (Sum.inl j)) 0 :=
  hasDerivAt_evalFReal_col_ray z r (Sum.inl j)

/-- Coefficient directional derivative of `Paper46System.evalFReal` along column `Sum.inr k`
equals the corresponding column entry `Paper46System.evalJReal z r (Sum.inr k)`. -/
theorem hasDerivAt_evalFReal_coeff_ray (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (k : Fin 17) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z (basisDir (Sum.inr k)) s) r)
      (Paper46System.evalJReal z r (Sum.inr k)) 0 :=
  hasDerivAt_evalFReal_col_ray z r (Sum.inr k)

/-- Coordinate partial derivative of `Paper46System.evalFReal` via single-column update
equals `Paper46System.evalJReal z r col₀`. -/
theorem hasDerivAt_evalFReal_updateCol (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (col₀ : Paper46System.ColIdx) :
    HasDerivAt (fun s => Paper46System.evalFReal (updateCol z col₀ s) r)
      (Paper46System.evalJReal z r col₀) (z col₀) := by
  have hγ :
      ∀ col : Paper46System.ColIdx,
        HasDerivAt (fun s => updateCol z col₀ s col) (basisDir col₀ col) (z col₀) := by
    intro col
    by_cases h : col = col₀
    · exact hasDerivAt_congr_deriv
        (hasDerivAt_congr_fun (hasDerivAt_id_real (z col₀))
          (fun s => by unfold updateCol; exact (ite_eq_left h).symm))
        (by unfold basisDir; exact (ite_eq_left h).symm)
    · exact hasDerivAt_congr_deriv
        (hasDerivAt_congr_fun (hasDerivAt_const_real (z col) (z col₀))
          (fun s => by unfold updateCol; exact (ite_eq_right h).symm))
        (by unfold basisDir; exact (ite_eq_right h).symm)
  have h := hasDerivAt_evalFReal_curve (updateCol z col₀) (basisDir col₀) (z col₀) r hγ
  exact hasDerivAt_congr_deriv h (by rw [updateCol_self, jacobianVecProd_basisDir])

/-- Abscissa coordinate partial derivative of `Paper46System.evalFReal`. -/
theorem hasDerivAt_evalFReal_abscissa_partial (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (j : Fin 16) :
    HasDerivAt (fun s => Paper46System.evalFReal (updateCol z (Sum.inl j) s) r)
      (Paper46System.evalJReal z r (Sum.inl j)) (z (Sum.inl j)) :=
  hasDerivAt_evalFReal_updateCol z r (Sum.inl j)

/-- Coefficient coordinate partial derivative of `Paper46System.evalFReal`. -/
theorem hasDerivAt_evalFReal_coeff_partial (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (k : Fin 17) :
    HasDerivAt (fun s => Paper46System.evalFReal (updateCol z (Sum.inr k) s) r)
      (Paper46System.evalJReal z r (Sum.inr k)) (z (Sum.inr k)) :=
  hasDerivAt_evalFReal_updateCol z r (Sum.inr k)

/-- Split `(x, c)` abscissa directional derivative of `Paper46System.residualReal`
equals the abscissa column of `Paper46System.jacobianReal`. -/
theorem hasDerivAt_residualReal_abscissa_ray (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (r : Paper46System.RowIdx) (j : Fin 16) :
    HasDerivAt
      (fun t => Paper46System.residualReal (fun i => if i = j then x i + t else x i) c r)
      (Paper46System.jacobianReal x c r (Sum.inl j)) 0 := by
  let z : Paper46System.ColIdx → ℝ := fun col =>
    match col with
    | Sum.inl i => x i
    | Sum.inr k => c k
  have h := hasDerivAt_evalFReal_abscissa_ray z r j
  have hfun :
      ∀ t : ℝ,
        Paper46System.evalFReal (rayVec z (basisDir (Sum.inl j)) t) r =
          Paper46System.residualReal (fun i => if i = j then x i + t else x i) c r := by
    intro t
    unfold Paper46System.evalFReal
    have hx :
        (fun i => rayVec z (basisDir (Sum.inl j)) t (Sum.inl i)) =
          (fun i => if i = j then x i + t else x i) := by
      funext i
      unfold rayVec basisDir
      by_cases hij : i = j
      · have hsum : (Sum.inl i : Paper46System.ColIdx) = Sum.inl j := by rw [hij]
        rw [ite_eq_left hsum, ite_eq_left hij]
        change x i + t * 1 = x i + t
        ring
      · have hne : (Sum.inl i : Paper46System.ColIdx) ≠ Sum.inl j :=
          fun hsum => hij (Sum.inl.inj hsum)
        rw [ite_eq_right hne, ite_eq_right hij]
        change x i + t * 0 = x i
        ring
    have hc :
        (fun k => rayVec z (basisDir (Sum.inl j)) t (Sum.inr k)) = c := by
      funext k
      unfold rayVec basisDir
      have hne : (Sum.inr k : Paper46System.ColIdx) ≠ Sum.inl j := by
        intro hsum
        cases hsum
      rw [ite_eq_right hne]
      change c k + t * 0 = c k
      ring
    rw [hx, hc]
  exact hasDerivAt_congr_fun h hfun

/-- Split `(x, c)` coefficient directional derivative of `Paper46System.residualReal`
equals the coefficient column of `Paper46System.jacobianReal`. -/
theorem hasDerivAt_residualReal_coeff_ray (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (r : Paper46System.RowIdx) (k₀ : Fin 17) :
    HasDerivAt
      (fun t => Paper46System.residualReal x (fun k => if k = k₀ then c k + t else c k) r)
      (Paper46System.jacobianReal x c r (Sum.inr k₀)) 0 := by
  let z : Paper46System.ColIdx → ℝ := fun col =>
    match col with
    | Sum.inl i => x i
    | Sum.inr k => c k
  have h := hasDerivAt_evalFReal_coeff_ray z r k₀
  have hfun :
      ∀ t : ℝ,
        Paper46System.evalFReal (rayVec z (basisDir (Sum.inr k₀)) t) r =
          Paper46System.residualReal x (fun k => if k = k₀ then c k + t else c k) r := by
    intro t
    unfold Paper46System.evalFReal
    have hx :
        (fun i => rayVec z (basisDir (Sum.inr k₀)) t (Sum.inl i)) = x := by
      funext i
      unfold rayVec basisDir
      have hne : (Sum.inl i : Paper46System.ColIdx) ≠ Sum.inr k₀ := by
        intro hsum
        cases hsum
      rw [ite_eq_right hne]
      change x i + t * 0 = x i
      ring
    have hc :
        (fun k => rayVec z (basisDir (Sum.inr k₀)) t (Sum.inr k)) =
          (fun k => if k = k₀ then c k + t else c k) := by
      funext k
      unfold rayVec basisDir
      by_cases hkk : k = k₀
      · have hsum : (Sum.inr k : Paper46System.ColIdx) = Sum.inr k₀ := by rw [hkk]
        rw [ite_eq_left hsum, ite_eq_left hkk]
        change c k + t * 1 = c k + t
        ring
      · have hne : (Sum.inr k : Paper46System.ColIdx) ≠ Sum.inr k₀ :=
          fun hsum => hkk (Sum.inr.inj hsum)
        rw [ite_eq_right hne, ite_eq_right hkk]
        change c k + t * 0 = c k
        ring
    rw [hx, hc]
  exact hasDerivAt_congr_fun h hfun

end Paper46Deriv

#print axioms Paper46Deriv.hasDerivAt_congr_deriv
#print axioms Paper46Deriv.hasDerivAt_congr_fun
#print axioms Paper46Deriv.hasDerivAt_const_real
#print axioms Paper46Deriv.hasDerivAt_id_real
#print axioms Paper46Deriv.hasDerivAt_add_real
#print axioms Paper46Deriv.hasDerivAt_sub_real
#print axioms Paper46Deriv.hasDerivAt_mul_real
#print axioms Paper46Deriv.hasDerivAt_const_mul_real
#print axioms Paper46Deriv.hasDerivAt_affine_real
#print axioms Paper46Deriv.hasDerivAt_chebReal_comp_pair
#print axioms Paper46Deriv.hasDerivAt_chebReal_comp
#print axioms Paper46Deriv.hasDerivAt_chebReal
#print axioms Paper46Deriv.hasDerivAt_chebD1Real_comp_pair
#print axioms Paper46Deriv.hasDerivAt_chebD1Real_comp
#print axioms Paper46Deriv.hasDerivAt_chebD1Real
#print axioms Paper46Deriv.realSumFrom_mul_right
#print axioms Paper46Deriv.realSumFrom_add
#print axioms Paper46Deriv.realSumFrom_zero_of_all_zero
#print axioms Paper46Deriv.realSumFrom_single
#print axioms Paper46Deriv.hasDerivAt_realSumFrom
#print axioms Paper46Deriv.hasDerivAt_weightedSumReal
#print axioms Paper46Deriv.hasDerivAt_weightedSumReal_both
#print axioms Paper46Deriv.hasDerivAt_oddChebValReal_comp
#print axioms Paper46Deriv.hasDerivAt_oddChebValReal
#print axioms Paper46Deriv.hasDerivAt_oddChebD1Real_comp
#print axioms Paper46Deriv.hasDerivAt_oddChebD1Real
#print axioms Paper46Deriv.hasDerivAt_oddChebValReal_both
#print axioms Paper46Deriv.hasDerivAt_oddChebD1Real_both
#print axioms Paper46Deriv.basisDir
#print axioms Paper46Deriv.rayVec
#print axioms Paper46Deriv.updateCol
#print axioms Paper46Deriv.jacobianVecProd
#print axioms Paper46Deriv.evalJReal_contact_abscissa
#print axioms Paper46Deriv.evalJReal_contact_coeff
#print axioms Paper46Deriv.evalJReal_endpoint_abscissa
#print axioms Paper46Deriv.evalJReal_endpoint_coeff
#print axioms Paper46Deriv.evalJReal_stationarity_abscissa
#print axioms Paper46Deriv.evalJReal_stationarity_coeff
#print axioms Paper46Deriv.rayVec_zero
#print axioms Paper46Deriv.updateCol_self
#print axioms Paper46Deriv.jacobianVecProd_basisDir
#print axioms Paper46Deriv.jacobianVecProd_contact
#print axioms Paper46Deriv.jacobianVecProd_endpoint
#print axioms Paper46Deriv.jacobianVecProd_stationarity
#print axioms Paper46Deriv.hasDerivAt_evalFReal_curve
#print axioms Paper46Deriv.hasDerivAt_evalFReal_ray_at
#print axioms Paper46Deriv.hasDerivAt_evalFReal_ray
#print axioms Paper46Deriv.hasDerivAt_evalFReal_col_ray
#print axioms Paper46Deriv.hasDerivAt_evalFReal_abscissa_ray
#print axioms Paper46Deriv.hasDerivAt_evalFReal_coeff_ray
#print axioms Paper46Deriv.hasDerivAt_evalFReal_updateCol
#print axioms Paper46Deriv.hasDerivAt_evalFReal_abscissa_partial
#print axioms Paper46Deriv.hasDerivAt_evalFReal_coeff_partial
#print axioms Paper46Deriv.hasDerivAt_residualReal_abscissa_ray
#print axioms Paper46Deriv.hasDerivAt_residualReal_coeff_ray
