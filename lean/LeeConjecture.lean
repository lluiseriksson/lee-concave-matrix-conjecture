/-
  Init-only Lean 4.36.0 formal verification of the core algebraic identities,
  sum-of-squares positivity bounds, arbitrary-measure discrete Choquet
  Cauchy-Schwarz inequality, sharpness identities, and exact integer power-law
  witnesses for the resolution of Eun-Young Lee (2011) / Audenaert-Kittaneh
  (2012, Problem 1) concave matrix inequality conjecture.

  Zero external dependencies (Init only), fully constructive proofs,
  axioms strictly inside {propext, Quot.sound}.
-/

namespace LeeConjecture

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have h' : 0 ≤ -x := by omega
    have eq1 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← eq1]
    exact Int.mul_nonneg h' h'

private theorem mul_two_eq (x : Int) : 2 * x = x + x := by omega

private theorem sq_sub_eq (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

/-- Exact m-summand square-completion identity (cleared denominators by 2*(s+1)*q^2):
    For s^2 = m,
      (s+1)^2 * lam^2 - 2*s*(s+1)*lam*q + 2*(s-1)*(s+1)*q^2
    = ((s+1)*lam - s*q)^2 + (m - 2)*q^2.
-/
theorem m_bound_square_completion (m s lam q : Int) (hs : s * s = m) :
    (s + 1) * (s + 1) * (lam * lam) - 2 * s * (s + 1) * lam * q +
      2 * (s - 1) * (s + 1) * (q * q) =
    ((s + 1) * lam - s * q) * ((s + 1) * lam - s * q) + (m - 2) * (q * q) := by
  rw [sq_sub_eq, ← hs]
  have h1 : (s + 1) * lam * ((s + 1) * lam) = (s + 1) * (s + 1) * (lam * lam) := by ac_rfl
  have h2 : 2 * ((s + 1) * lam * (s * q)) = 2 * s * (s + 1) * lam * q := by ac_rfl
  have h3 : (s * q) * (s * q) = (s * s) * (q * q) := by ac_rfl
  have h4 : 2 * (s - 1) * (s + 1) = s * s + (s * s - 2) := by
    have e : (s - 1) * (s + 1) = s * s - 1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      omega
    rw [Int.mul_assoc, e]
    omega
  rw [h1, h2, h3, h4]
  have h5 : (s * s + (s * s - 2)) * (q * q) = s * s * (q * q) + (s * s - 2) * (q * q) :=
    Int.add_mul _ _ _
  rw [h5]
  omega

/-- Nonnegativity of the m-summand eigenvalue quadratic for every m >= 2. -/
theorem m_bound_nonneg (m s lam q : Int) (hs : s * s = m) (hm : 2 ≤ m) :
    0 ≤ (s + 1) * (s + 1) * (lam * lam) - 2 * s * (s + 1) * lam * q +
      2 * (s - 1) * (s + 1) * (q * q) := by
  rw [m_bound_square_completion m s lam q hs]
  have h1 : 0 ≤ ((s + 1) * lam - s * q) * ((s + 1) * lam - s * q) := sq_nonneg _
  have h2 : 0 ≤ (m - 2) * (q * q) := Int.mul_nonneg (by omega) (sq_nonneg q)
  omega

/-- Strict positivity of the m-summand eigenvalue quadratic for every m >= 3 and q >= 1. -/
theorem m_bound_pos_of_ge_three (m s lam q : Int) (hs : s * s = m) (hm : 3 ≤ m) (hq : 1 ≤ q) :
    0 < (s + 1) * (s + 1) * (lam * lam) - 2 * s * (s + 1) * lam * q +
      2 * (s - 1) * (s + 1) * (q * q) := by
  rw [m_bound_square_completion m s lam q hs]
  have h1 : 0 ≤ ((s + 1) * lam - s * q) * ((s + 1) * lam - s * q) := sq_nonneg _
  have hq2 : 1 ≤ q * q := by
    have : 1 * 1 ≤ q * q := Int.mul_le_mul hq hq (by omega) (by omega)
    omega
  have h2 : 1 ≤ (m - 2) * (q * q) := by
    have : 1 * 1 ≤ (m - 2) * (q * q) := Int.mul_le_mul (by omega) hq2 (by omega) (by omega)
    omega
  omega

/-- Exact dimension-sharp core sum-of-squares identity (cleared by 2*(s+1)*q^2):
    With gamma = (s+1)/2, lbar = l/q, mu1 = u/q:
      u^2 + (s+1)^2 * l^2 - 2*(s+1)*u*l + 2*(s+1)*u*q - 2*(s+1)*q^2
    = (u - (s+1)*(l - q))^2 + 2*(s+1)^2*(l - q)*q + (s - 1)*(s + 1)*q^2.
-/
theorem n_bound_core_sos (s l u q : Int) :
    u * u + (s + 1) * (s + 1) * (l * l) - 2 * (s + 1) * u * l +
      2 * (s + 1) * u * q - 2 * (s + 1) * (q * q) =
    (u - (s + 1) * (l - q)) * (u - (s + 1) * (l - q)) +
      2 * (s + 1) * (s + 1) * (l - q) * q + (s - 1) * (s + 1) * (q * q) := by
  rw [sq_sub_eq]
  have h1 : 2 * (u * ((s + 1) * (l - q))) = 2 * (s + 1) * u * l - 2 * (s + 1) * u * q := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have a1 : 2 * (u * ((s + 1) * l)) = 2 * (s + 1) * u * l := by ac_rfl
    have a2 : 2 * (u * ((s + 1) * q)) = 2 * (s + 1) * u * q := by ac_rfl
    rw [a1, a2]
  have h2 :
      ((s + 1) * (l - q)) * ((s + 1) * (l - q)) =
        (s + 1) * (s + 1) * (l * l) - 2 * (s + 1) * (s + 1) * l * q +
          (s + 1) * (s + 1) * (q * q) := by
    have r1 : ((s + 1) * (l - q)) * ((s + 1) * (l - q)) =
        (s + 1) * (s + 1) * ((l - q) * (l - q)) := by ac_rfl
    rw [r1, sq_sub_eq, Int.mul_add, Int.mul_sub]
    have r2 : (s + 1) * (s + 1) * (2 * (l * q)) = 2 * (s + 1) * (s + 1) * l * q := by ac_rfl
    rw [r2]
  have h3 :
      2 * (s + 1) * (s + 1) * (l - q) * q =
        2 * (s + 1) * (s + 1) * l * q - 2 * (s + 1) * (s + 1) * (q * q) := by
    rw [Int.mul_sub, Int.sub_mul]
    have b1 : 2 * (s + 1) * (s + 1) * q * q = 2 * (s + 1) * (s + 1) * (q * q) := by ac_rfl
    rw [b1]
  have h4 :
      (s + 1) * (s + 1) * (q * q) - 2 * (s + 1) * (s + 1) * (q * q) +
        (s - 1) * (s + 1) * (q * q) = -(2 * (s + 1) * (q * q)) := by
    have c1 : (s + 1) * (s + 1) - 2 * (s + 1) * (s + 1) + (s - 1) * (s + 1) = -(2 * (s + 1)) := by
      have e1 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      have e2 : (s - 1) * (s + 1) = s * s - 1 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]
        omega
      rw [Int.mul_assoc, e1, e2]
      omega
    have c2 := congrArg (fun z => z * (q * q)) c1
    rw [Int.add_mul, Int.sub_mul, Int.neg_mul] at c2
    exact c2
  rw [h1, h2, h3]
  omega

/-- Nonnegativity of the dimension-sharp core quadratic for all s >= 1, q >= 1, l >= q. -/
theorem n_bound_core_nonneg (s l u q : Int) (hs : 1 ≤ s) (hq : 1 ≤ q) (hl : q ≤ l) :
    0 ≤ u * u + (s + 1) * (s + 1) * (l * l) - 2 * (s + 1) * u * l +
      2 * (s + 1) * u * q - 2 * (s + 1) * (q * q) := by
  rw [n_bound_core_sos]
  have h1 : 0 ≤ (u - (s + 1) * (l - q)) * (u - (s + 1) * (l - q)) := sq_nonneg _
  have h2 : 0 ≤ 2 * (s + 1) * (s + 1) * (l - q) * q := by
    have a : 0 ≤ 2 * (s + 1) * (s + 1) := Int.mul_nonneg (by omega) (by omega)
    have b : 0 ≤ (l - q) * q := Int.mul_nonneg (by omega) (by omega)
    have c : 2 * (s + 1) * (s + 1) * (l - q) * q = (2 * (s + 1) * (s + 1)) * ((l - q) * q) := by
      simp [Int.mul_assoc]
    rw [c]
    exact Int.mul_nonneg a b
  have h3 : 0 ≤ (s - 1) * (s + 1) * (q * q) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg q)
  omega

/-- Strict positivity of the dimension-sharp core quadratic for s >= 2, q >= 1, l >= q. -/
theorem n_bound_core_pos (s l u q : Int) (hs : 2 ≤ s) (hq : 1 ≤ q) (hl : q ≤ l) :
    0 < u * u + (s + 1) * (s + 1) * (l * l) - 2 * (s + 1) * u * l +
      2 * (s + 1) * u * q - 2 * (s + 1) * (q * q) := by
  rw [n_bound_core_sos]
  have h1 : 0 ≤ (u - (s + 1) * (l - q)) * (u - (s + 1) * (l - q)) := sq_nonneg _
  have h2 : 0 ≤ 2 * (s + 1) * (s + 1) * (l - q) * q := by
    have a : 0 ≤ 2 * (s + 1) * (s + 1) := Int.mul_nonneg (by omega) (by omega)
    have b : 0 ≤ (l - q) * q := Int.mul_nonneg (by omega) (by omega)
    have c : 2 * (s + 1) * (s + 1) * (l - q) * q = (2 * (s + 1) * (s + 1)) * ((l - q) * q) := by
      simp [Int.mul_assoc]
    rw [c]
    exact Int.mul_nonneg a b
  have hq2 : 1 ≤ q * q := by
    have : 1 * 1 ≤ q * q := Int.mul_le_mul hq hq (by omega) (by omega)
    omega
  have hs1 : 3 ≤ (s - 1) * (s + 1) := by
    have : 1 * 3 ≤ (s - 1) * (s + 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have h3 : 3 ≤ (s - 1) * (s + 1) * (q * q) := by
    have : 3 * 1 ≤ (s - 1) * (s + 1) * (q * q) := Int.mul_le_mul hs1 hq2 (by omega) (by omega)
    omega
  omega

/-- Exact coefficient cancellation in the linear m-matrix AM-GM bound at t = 1/(sqrt(m)+1). -/
theorem linear_amgm_cancellation (m s : Int) (hs : s * s = m) :
    2 * (s + 1) + (m - 1) - (s + 1) * (s + 1) = 0 := by
  rw [← hs, Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- Exact sharpness identity for d equiangular rank-1 matrices with c = 1/(sqrt(d)+1). -/
theorem sharpness_equiangular_identity (d s : Int) (hs : s * s = d) :
    2 * (d * ((s + 1) * (s + 1)) + d * (d - 1) * (s + 1)) =
    (s + 1) * (d * ((s + 1) * (s + 1)) + d * (d - 1)) := by
  have e : (s + 1) * (s + 1) = d + 2 * s + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, hs]
    omega
  rw [e]
  have lhs1 :
      2 * (d * (d + 2 * s + 1) + d * (d - 1) * (s + 1)) =
        2 * d * (d * s + 2 * d + s) := by
    have k1 : d * (d - 1) * (s + 1) = d * (d * s + d - s - 1) := by
      rw [Int.mul_assoc]
      congr 1
      rw [Int.sub_mul, Int.mul_add]
      omega
    rw [k1, ← Int.mul_add, ← Int.mul_assoc]
    congr 1
    omega
  have rhs1 :
      (s + 1) * (d * (d + 2 * s + 1) + d * (d - 1)) =
        2 * d * (d * s + 2 * d + s) := by
    have k2 : d * (d + 2 * s + 1) + d * (d - 1) = d * (2 * d + 2 * s) := by
      rw [← Int.mul_add]
      congr 1
      omega
    rw [k2]
    have k3 : (s + 1) * (d * (2 * d + 2 * s)) = d * ((s + 1) * (2 * d + 2 * s)) := by
      simp [Int.mul_left_comm]
    rw [k3]
    have k4 : (s + 1) * (2 * d + 2 * s) = 2 * (d * s + 2 * d + s) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have s2 : s * (2 * s) = 2 * d := by
        have : s * (2 * s) = 2 * (s * s) := by ac_rfl
        rw [this, hs]
      have sd : s * (2 * d) = 2 * (d * s) := by ac_rfl
      rw [s2, sd]
      omega
    rw [k4]
    ac_rfl
  rw [lhs1, rhs1]

/-- Weighted sums for arbitrary finite positive discrete measures. -/
def wSumXY : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, y) :: rest => w * x * y + wSumXY rest

def wSumXX : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, _) :: rest => w * x * x + wSumXX rest

def wSumYY : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, y) :: rest => w * y * y + wSumYY rest

def allWeightsNonneg : List (Int × Int × Int) → Prop
  | [] => True
  | (w, _, _) :: rest => 0 ≤ w ∧ allWeightsNonneg rest

/-- Lagrange cross-sum: sum_j w_j * (x * y_j - x_j * y)^2. -/
private def wCross (x y : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | (w', x', y') :: rest =>
    w' * ((x * y' - x' * y) * (x * y' - x' * y)) + wCross x y rest

private theorem wCross_nonneg (x y : Int) (L : List (Int × Int × Int)) (h : allWeightsNonneg L) :
    0 ≤ wCross x y L := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons hd tl ih =>
    match hd with
    | (w', x', y') =>
      dsimp only [wCross, allWeightsNonneg] at h ⊢
      have h1 : 0 ≤ w' * ((x * y' - x' * y) * (x * y' - x' * y)) :=
        Int.mul_nonneg h.1 (sq_nonneg _)
      have h2 : 0 ≤ wCross x y tl := ih h.2
      exact Int.add_nonneg h1 h2

private theorem wCross_eq (x y : Int) (L : List (Int × Int × Int)) :
    wCross x y L = x * x * wSumYY L + y * y * wSumXX L - 2 * (x * y * wSumXY L) := by
  induction L with
  | nil =>
    dsimp [wCross, wSumXX, wSumYY, wSumXY]
    rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero]
    rfl
  | cons hd tl ih =>
    match hd with
    | (w', x', y') =>
      dsimp only [wCross, wSumXX, wSumYY, wSumXY]
      rw [ih, sq_sub_eq, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have a1 : w' * ((x * y') * (x * y')) = x * x * (w' * y' * y') := by ac_rfl
      have a2 : w' * (2 * ((x * y') * (x' * y))) = 2 * (x * y * (w' * x' * y')) := by ac_rfl
      have a3 : w' * ((x' * y) * (x' * y)) = y * y * (w' * x' * x') := by ac_rfl
      rw [a1, a2, a3]
      omega

/-- Arbitrary-measure discrete Choquet-Cauchy-Schwarz inequality:
    For any finite nonnegative measure {w_i >= 0} and any values x_i, y_i,
      (sum w_i x_i y_i)^2 <= (sum w_i x_i^2) * (sum w_i y_i^2).
-/
theorem discrete_choquet_cauchy_schwarz (L : List (Int × Int × Int)) (h : allWeightsNonneg L) :
    wSumXY L * wSumXY L ≤ wSumXX L * wSumYY L := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons hd tl ih =>
    match hd with
    | (w, x, y) =>
      dsimp only [wSumXY, wSumXX, wSumYY, allWeightsNonneg] at h ⊢
      have hCS : wSumXY tl * wSumXY tl ≤ wSumXX tl * wSumYY tl := ih h.2
      have hDiff :
          (w * x * x + wSumXX tl) * (w * y * y + wSumYY tl) -
            (w * x * y + wSumXY tl) * (w * x * y + wSumXY tl) =
            w * wCross x y tl + (wSumXX tl * wSumYY tl - wSumXY tl * wSumXY tl) := by
        rw [wCross_eq]
        have p1 : (w * x * x) * (w * y * y) = (w * x * y) * (w * x * y) := by ac_rfl
        have p2 : (w * x * x) * wSumYY tl = w * (x * x * wSumYY tl) := by ac_rfl
        have p3 : wSumXX tl * (w * y * y) = w * (y * y * wSumXX tl) := by ac_rfl
        have p4 : (w * x * y) * wSumXY tl = w * (x * y * wSumXY tl) := by ac_rfl
        have p5 : wSumXY tl * (w * x * y) = w * (x * y * wSumXY tl) := by ac_rfl
        have p6 : w * (2 * (x * y * wSumXY tl)) =
            w * (x * y * wSumXY tl) + w * (x * y * wSumXY tl) := by
          rw [mul_two_eq, Int.mul_add]
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
            p1, p2, p3, p4, p5, Int.mul_sub, Int.mul_add, p6]
        omega
      have hCnn : 0 ≤ w * wCross x y tl := Int.mul_nonneg h.1 (wCross_nonneg x y tl h.2)
      omega

/-- Exact integer certification that c_2(t^(9/10), 2, 2) > 1 strictly:
    For A = |e1><e1|, B = |e1><(5/13, 12/13)|,
    |||A+B|^(9/10)||_2^2 > |||A|^(9/10) + |B|^(9/10)||_2^2
    is algebraically equivalent to (36/13)^9 > (388/169)^10, i.e., 36^9 * 13^11 > 388^10.
-/
theorem power_nine_tenths_witness : (388 : Nat) ^ 10 < (36 : Nat) ^ 9 * (13 : Nat) ^ 11 := by
  decide

/-- Exact integer certification that dropping concavity (f(t) = t^2) violates
    the sqrt((1 + sqrt(2))/2) bound at A = B = 1:
    16 > 2 + 2*sqrt(2) <=> (16 - 2)^2 > 2 * 2^2 <=> 196 > 8.
-/
theorem nonconcave_square_violates_bound : 2 * 2 * 2 < (16 - 2) * (16 - 2) := by
  decide

end LeeConjecture
