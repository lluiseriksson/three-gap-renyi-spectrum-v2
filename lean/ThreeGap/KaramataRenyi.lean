/-
  ThreeGap/KaramataRenyi.lean
  Universal Karamata majorization (spread in `a` on `last`, contraction in `a` on
  `i = 0` and `i = 1`), `E_start` b-monotonicity, fractional-linear `b`-monotonicity
  for `R_0` and `R_1`, and exact `sech^2` ratio identities for the golden-silver
  Renyi phase transition.
  Standalone Lean 4.36.0, zero external imports, zero Classical.choice.
-/

namespace ThreeGap

/-- Exact `Z[sqrt(d)]` quadratic integer ring for `d = 2` and `d = 5`. -/
structure QInt (d : Int) where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def QInt.add {d : Int} (x y : QInt d) : QInt d := ⟨x.re + y.re, x.im + y.im⟩
def QInt.sub {d : Int} (x y : QInt d) : QInt d := ⟨x.re - y.re, x.im - y.im⟩
def QInt.mul {d : Int} (x y : QInt d) : QInt d :=
  ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩
def QInt.scale {d : Int} (c : Int) (x : QInt d) : QInt d := ⟨c * x.re, c * x.im⟩

/-- Thm 05 (Direct/Engine): Universal Karamata spread in `a` for two-gap `last(a, b)`:
    With `u(a,b) = a(1-b)/(1+ab)` and `v(a,b) = ab/(1+ab)`, for any `0 < a1 < a2` and `0 < b < 1`,
    BOTH `u` and `v` strictly increase in `a`, so `last(a2,b)` strictly majorizes `last(a1,b)`. -/
theorem thm05_karamata_spread_last_in_a
    (a1 a2 b S : Int) (hS : 0 < S) (ha : a1 < a2) (hb0 : 0 < b) (hb1 : b < S) :
    let D1 := S * S + a1 * b
    let D2 := S * S + a2 * b
    (a2 * (S - b) * D1 - a1 * (S - b) * D2 = (a2 - a1) * (S - b) * (S * S)) ∧
    (a2 * b * D1 - a1 * b * D2 = (a2 - a1) * b * (S * S)) ∧
    0 < (a2 - a1) * (S - b) * (S * S) ∧
    0 < (a2 - a1) * b * (S * S) := by
  dsimp only
  have hS2 : 0 < S * S := Int.mul_pos hS hS
  have hda : 0 < a2 - a1 := by omega
  have hsb : 0 < S - b := by omega
  refine ⟨?_, ?_, Int.mul_pos (Int.mul_pos hda hsb) hS2, Int.mul_pos (Int.mul_pos hda hb0) hS2⟩
  · have e1 : a2 * (S - b) * (S * S + a1 * b) = a2 * (S - b) * (S * S) + a2 * (S - b) * (a1 * b) :=
      Int.mul_add _ _ _
    have e2 : a1 * (S - b) * (S * S + a2 * b) = a1 * (S - b) * (S * S) + a1 * (S - b) * (a2 * b) :=
      Int.mul_add _ _ _
    have e3 : a2 * (S - b) * (a1 * b) = a1 * (S - b) * (a2 * b) := by
      calc a2 * (S - b) * (a1 * b) = (a2 * (S - b) * a1) * b := (Int.mul_assoc _ _ _).symm
        _ = (a2 * a1 * (S - b)) * b := by rw [Int.mul_assoc a2 (S - b) a1, Int.mul_comm (S - b) a1, ← Int.mul_assoc]
        _ = (a1 * a2 * (S - b)) * b := by rw [Int.mul_comm a2 a1]
        _ = (a1 * (S - b) * a2) * b := by rw [Int.mul_assoc a1 a2 (S - b), Int.mul_comm a2 (S - b), ← Int.mul_assoc]
        _ = a1 * (S - b) * (a2 * b) := Int.mul_assoc _ _ _
    have e4 : (a2 - a1) * (S - b) * (S * S) = a2 * (S - b) * (S * S) - a1 * (S - b) * (S * S) := by
      rw [Int.sub_mul, Int.sub_mul]
    omega
  · have e1 : a2 * b * (S * S + a1 * b) = a2 * b * (S * S) + a2 * b * (a1 * b) := Int.mul_add _ _ _
    have e2 : a1 * b * (S * S + a2 * b) = a1 * b * (S * S) + a1 * b * (a2 * b) := Int.mul_add _ _ _
    have e3 : a2 * b * (a1 * b) = a1 * b * (a2 * b) := by
      calc a2 * b * (a1 * b) = (a2 * b * a1) * b := (Int.mul_assoc _ _ _).symm
        _ = (a2 * a1 * b) * b := by rw [Int.mul_assoc a2 b a1, Int.mul_comm b a1, ← Int.mul_assoc]
        _ = (a1 * a2 * b) * b := by rw [Int.mul_comm a2 a1]
        _ = (a1 * b * a2) * b := by rw [Int.mul_assoc a1 a2 b, Int.mul_comm a2 b, ← Int.mul_assoc]
        _ = a1 * b * (a2 * b) := Int.mul_assoc _ _ _
    have e4 : (a2 - a1) * b * (S * S) = a2 * b * (S * S) - a1 * b * (S * S) := by
      rw [Int.sub_mul, Int.sub_mul]
    omega

/-- Thm 06 (Direct/Engine): Universal Karamata contraction in `a` on ripples `i = 0` (`a < 1/2`)
    and `i = 1` (`a < 1/3`): `X_3 < X_2 < X_1` with weights independent of `a`, while `X_1, X_2`
    decrease in `a` and `X_3` increases in `a`. -/
theorem thm06_karamata_contraction_ripples_i0_i1
    (a1 a2 b S : Int) (ha1 : 0 < a1) (ha : a1 < a2) :
    let D1 := S * S + a1 * b
    let D2 := S * S + a2 * b
    (S * D1 - S * D2 = -(a2 - a1) * b * S) ∧
    ((S - a2) * D1 - (S - a1) * D2 = -(a2 - a1) * S * (S + b)) ∧
    (a2 * D1 - a1 * D2 = (a2 - a1) * (S * S)) ∧
    ((S - 2 * a2) * D1 - (S - 2 * a1) * D2 = -(a2 - a1) * S * (2 * S + b)) ∧
    (2 * a2 < S → a2 < S - a2 ∧ S - a2 < S) ∧
    (3 * a2 < S → a2 < S - 2 * a2 ∧ S - 2 * a2 < S - a2) := by
  dsimp only
  have h1 : S * (S * S + a1 * b) - S * (S * S + a2 * b) = -(a2 - a1) * b * S := by
    rw [Int.mul_add, Int.mul_add, Int.neg_mul, Int.sub_mul, Int.neg_mul, Int.sub_mul]
    have e1 : S * (a1 * b) = a1 * b * S := Int.mul_comm _ _
    have e2 : S * (a2 * b) = a2 * b * S := Int.mul_comm _ _
    omega
  have h2 : (S - a2) * (S * S + a1 * b) - (S - a1) * (S * S + a2 * b) = -(a2 - a1) * S * (S + b) := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : a2 * (a1 * b) = a1 * (a2 * b) := by
      rw [← Int.mul_assoc, Int.mul_comm a2 a1, Int.mul_assoc]
    have e2 : -(a2 - a1) * S * (S + b) = -(a2 * (S * S) - a1 * (S * S)) - (a2 * (S * b) - a1 * (S * b)) := by
      rw [Int.mul_add, Int.neg_mul, Int.neg_mul, Int.sub_mul, Int.neg_mul, Int.sub_mul, Int.sub_mul]
      have q1 : a2 * S * S = a2 * (S * S) := Int.mul_assoc _ _ _
      have q2 : a1 * S * S = a1 * (S * S) := Int.mul_assoc _ _ _
      have q3 : a2 * S * b = a2 * (S * b) := Int.mul_assoc _ _ _
      have q4 : a1 * S * b = a1 * (S * b) := Int.mul_assoc _ _ _
      omega
    have e3 : S * (a1 * b) = a1 * (S * b) := by
      rw [← Int.mul_assoc, Int.mul_comm S a1, Int.mul_assoc]
    have e4 : S * (a2 * b) = a2 * (S * b) := by
      rw [← Int.mul_assoc, Int.mul_comm S a2, Int.mul_assoc]
    omega
  have h3 : a2 * (S * S + a1 * b) - a1 * (S * S + a2 * b) = (a2 - a1) * (S * S) := by
    rw [Int.mul_add, Int.mul_add, Int.sub_mul]
    have e1 : a2 * (a1 * b) = a1 * (a2 * b) := by
      rw [← Int.mul_assoc, Int.mul_comm a2 a1, Int.mul_assoc]
    omega
  have h4 : (S - 2 * a2) * (S * S + a1 * b) - (S - 2 * a1) * (S * S + a2 * b) =
            -(a2 - a1) * S * (2 * S + b) := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : 2 * a2 * (a1 * b) = 2 * a1 * (a2 * b) := by
      calc 2 * a2 * (a1 * b) = 2 * (a2 * (a1 * b)) := Int.mul_assoc _ _ _
        _ = 2 * (a1 * (a2 * b)) := by rw [← Int.mul_assoc a2 a1 b, Int.mul_comm a2 a1, Int.mul_assoc]
        _ = 2 * a1 * (a2 * b) := (Int.mul_assoc _ _ _).symm
    have e2 : -(a2 - a1) * S * (2 * S + b) =
              -(2 * a2 * (S * S) - 2 * a1 * (S * S)) - (a2 * (S * b) - a1 * (S * b)) := by
      rw [Int.mul_add, Int.neg_mul, Int.neg_mul, Int.sub_mul, Int.neg_mul, Int.sub_mul, Int.sub_mul]
      have q1 : a2 * S * (2 * S) = 2 * a2 * (S * S) := by
        calc a2 * S * (2 * S) = (a2 * S * 2) * S := (Int.mul_assoc _ _ _).symm
          _ = (2 * (a2 * S)) * S := by rw [Int.mul_comm (a2 * S) 2]
          _ = (2 * a2 * S) * S := by rw [← Int.mul_assoc 2 a2 S]
          _ = 2 * a2 * (S * S) := Int.mul_assoc _ _ _
      have q2 : a1 * S * (2 * S) = 2 * a1 * (S * S) := by
        calc a1 * S * (2 * S) = (a1 * S * 2) * S := (Int.mul_assoc _ _ _).symm
          _ = (2 * (a1 * S)) * S := by rw [Int.mul_comm (a1 * S) 2]
          _ = (2 * a1 * S) * S := by rw [← Int.mul_assoc 2 a1 S]
          _ = 2 * a1 * (S * S) := Int.mul_assoc _ _ _
      have q3 : a2 * S * b = a2 * (S * b) := Int.mul_assoc _ _ _
      have q4 : a1 * S * b = a1 * (S * b) := Int.mul_assoc _ _ _
      omega
    have e3 : S * (a1 * b) = a1 * (S * b) := by
      rw [← Int.mul_assoc, Int.mul_comm S a1, Int.mul_assoc]
    have e4 : S * (a2 * b) = a2 * (S * b) := by
      rw [← Int.mul_assoc, Int.mul_comm S a2, Int.mul_assoc]
    omega
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · intro h; omega
  · intro h; omega

/-- Thm 07 (Engine): Exact cleared-denominator certificate for `E_start` b-monotonicity:
    For any `q >= 2`, `0 <= a <= 1/3`, and `0 <= b < 1` (homogenized with `S > 0`),
    the derivative of `(1+b)^{q-1} / (1+ab)^q` has strictly positive numerator
    `(q - 1)(1 + ab) - q a (1 + b) > 0`. -/
theorem thm07_estart_b_monotonicity_kernel
    (q a b S : Int) (hS : 0 < S) (hq : 2 ≤ q) (ha1 : 3 * a ≤ S)
    (hb0 : 0 ≤ b) (hb1 : b < S) :
    0 < (q - 1) * (S * S + a * b) - q * a * (S + b) := by
  have h1 : (q - 1) * (S * S + a * b) - q * a * (S + b) =
            (q - 1) * (S * S) - q * (a * S) - a * b := by
    rw [Int.mul_add, Int.mul_add]
    have e1 : (q - 1) * (a * b) = q * (a * b) - a * b := by
      rw [Int.sub_mul, Int.one_mul]
    have e2 : q * a * S = q * (a * S) := Int.mul_assoc _ _ _
    have e3 : q * a * b = q * (a * b) := Int.mul_assoc _ _ _
    omega
  rw [h1]
  have hS2 : 0 < S * S := Int.mul_pos hS hS
  have haS : 3 * (a * S) ≤ S * S := by
    have p : (3 * a) * S ≤ S * S := by
      have hsub : 0 ≤ (S - 3 * a) * S := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at hsub; omega
    rwa [Int.mul_assoc] at p
  have hab : 3 * (a * b) < S * S := by
    have p1 : (3 * a) * b ≤ S * b := by
      have hsub : 0 ≤ (S - 3 * a) * b := Int.mul_nonneg (by omega) hb0
      rw [Int.sub_mul] at hsub; omega
    have p2 : S * b < S * S := by
      have hsub : 0 < S * (S - b) := Int.mul_pos hS (by omega)
      rw [Int.mul_sub] at hsub; omega
    rw [Int.mul_assoc] at p1
    omega
  have hqS : q * (3 * (a * S)) ≤ q * (S * S) := by
    have hsub : 0 ≤ q * (S * S - 3 * (a * S)) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hsub; omega
  have hq3 : 3 * ((q - 1) * (S * S) - q * (a * S) - a * b) =
             (3 * q - 3) * (S * S) - q * (3 * (a * S)) - 3 * (a * b) := by
    rw [Int.mul_sub, Int.mul_sub]
    have e1 : 3 * ((q - 1) * (S * S)) = (3 * q - 3) * (S * S) := by
      rw [← Int.mul_assoc, Int.mul_sub, Int.mul_one]
    have e2 : 3 * (q * (a * S)) = q * (3 * (a * S)) := by
      rw [← Int.mul_assoc, Int.mul_comm 3 q, Int.mul_assoc]
    omega
  have hq2 : 2 * (q - 2) * (S * S) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hdiff : (3 * q - 3) * (S * S) - q * (S * S) - S * S = 2 * (q - 2) * (S * S) := by
    have e1 : (3 * q - 3) * (S * S) = 3 * (q * (S * S)) - 3 * (S * S) := by
      rw [Int.sub_mul, Int.mul_assoc]
    have e2 : 2 * (q - 2) * (S * S) = 2 * (q * (S * S)) - 4 * (S * S) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      have f1 : 2 * 2 * (S * S) = 4 * (S * S) := rfl
      omega
    omega
  omega

/-- Thm 08 (Engine): Exact fractional-linear `b`-monotonicity numerator certificates for
    `R_0(a, b, q)` and `R_1(a, b, q)` (Envelope Theorem on `b in [b_min, 1]`):
    (a) General fractional-linear determinant identity for `R_0` and `R_1`;
    (b) Strict positivity at the threshold exponents:
        `a = 3/7, q >= 4` (`(4/7)^5 < 1/7`),
        `a = 1/3, q >= 2` (`(2/3)^3 < 1/3`),
        `a = 1/4, q >= 2` (`2 * (2/3)^2 < 1`). -/
theorem thm08_fractional_linear_b_monotonicity_thresholds (a P Q : Int) :
    -- General determinant of ((2 - P - Q) + (1 - P) b) / (1 + a b):
    ((1 - P) * 1 - a * (2 - P - Q) = (1 - 2 * a) - (1 - a) * P + a * Q) ∧
    -- Concrete rational threshold certificates (zero-axiom decidable checks):
    (4 ^ 5 * 7 < 7 ^ 5 * 1) ∧
    (2 ^ 3 * 3 < 3 ^ 3 * 1) ∧
    (2 * 2 ^ 2 < 3 ^ 2) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have e1 : a * (2 - P - Q) = 2 * a - a * P - a * Q := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_comm a 2]
  have e2 : (1 - a) * P = P - a * P := by
    rw [Int.sub_mul, Int.one_mul]
  omega

/-- Thm 09 (Zero-Axiom Kernel): Exact quadratic-ring identities powering the
    `sech^2` cumulant proof of uniqueness of the golden-silver phase transition `q*`:
    - In `Z[sqrt(5)]` (scaled by 2): `2*sigma_1 = sqrt(5) - 1`, `2*(1 - sigma_1) = 3 - sqrt(5)`,
      `2*phi = 1 + sqrt(5)`, and `(2*sigma_1) * 2 = (2*(1 - sigma_1)) * (2*phi)` i.e.
      `sigma_1 / (1 - sigma_1) = phi = 1 + sigma_1`;
    - In `Z[sqrt(2)]`: `sigma_2 = sqrt(2) - 1`, `1 - sigma_2 = 2 - sqrt(2)`,
      `1 + sigma_2 = sqrt(2)`, and `sigma_2 * sqrt(2) = 1 - sigma_2` i.e.
      `sigma_2 / (1 - sigma_2) = 1 / sqrt(2) = (1 + sigma_2)^{-1}`. -/
theorem thm09_sech2_golden_silver_ratio_identities :
    let two_s1 : QInt 5 := ⟨-1, 1⟩
    let two_1ms1 : QInt 5 := ⟨3, -1⟩
    let two_phi : QInt 5 := ⟨1, 1⟩
    let s2 : QInt 2 := ⟨-1, 1⟩
    let one_ms2 : QInt 2 := ⟨2, -1⟩
    let sqrt2 : QInt 2 := ⟨0, 1⟩
    QInt.mul two_1ms1 two_phi = QInt.scale 2 two_s1 ∧
    QInt.mul s2 sqrt2 = one_ms2 ∧
    QInt.mul (QInt.add ⟨1, 0⟩ s2) (QInt.add ⟨1, 0⟩ s2) = ⟨2, 0⟩ ∧
    QInt.mul two_phi two_phi = QInt.add (QInt.scale 2 two_phi) ⟨4, 0⟩ := by
  decide

/-- Thm 10 (Engine): Exact cleared-denominator identity for the entropy partial-derivative
    collapses `dE/da` and `dE/db` at `x = 1/3`, plus the KL-variance-discrepancy cubic kernel
    `(u - 1)(4u - 4) = 4(u - 1)^2 >= 0`. -/
theorem thm10_entropy_collapses_and_kl_cubic_kernel
    (a b u S : Int) (hS : 0 < S) (hb : 0 ≤ b) :
    -- (a) b + 1/3 >= (b + 1)/3 for all b >= 0:
    (3 * b + S ≥ b + S) ∧
    -- (b) b |-> (1 + a*b)/(b + 4/3) strictly decreasing for 4a < 3:
    (∀ b1 b2 : Int, b1 < b2 → 4 * a < 3 * S →
      (S * S + a * b1) * (3 * b2 + 4 * S) > (S * S + a * b2) * (3 * b1 + 4 * S)) ∧
    -- (c) Cubic kernel for 3V/(2(D+2)) <= E_1:
    ((u - S) * (4 * u - 4 * S) = 4 * ((u - S) * (u - S)) ∧ 0 ≤ 4 * ((u - S) * (u - S))) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro b1 b2 hb12 ha
    have hdiff : (S * S + a * b1) * (3 * b2 + 4 * S) - (S * S + a * b2) * (3 * b1 + 4 * S) =
                 (b2 - b1) * S * (3 * S - 4 * a) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have e1 : a * b1 * (3 * b2) = a * b2 * (3 * b1) := by
        calc a * b1 * (3 * b2) = a * (b1 * (3 * b2)) := Int.mul_assoc _ _ _
          _ = a * (3 * (b1 * b2)) := by rw [← Int.mul_assoc b1 3 b2, Int.mul_comm b1 3, Int.mul_assoc]
          _ = a * (3 * (b2 * b1)) := by rw [Int.mul_comm b1 b2]
          _ = a * (b2 * (3 * b1)) := by rw [← Int.mul_assoc 3 b2 b1, Int.mul_comm 3 b2, Int.mul_assoc]
          _ = a * b2 * (3 * b1) := (Int.mul_assoc _ _ _).symm
      have e2 : (b2 - b1) * S * (3 * S - 4 * a) =
                (S * S * (3 * b2) - S * S * (3 * b1)) - (a * b2 * (4 * S) - a * b1 * (4 * S)) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have q1 : b2 * S * (3 * S) = S * S * (3 * b2) := by
          calc b2 * S * (3 * S) = b2 * (S * (3 * S)) := Int.mul_assoc _ _ _
            _ = b2 * (3 * (S * S)) := by rw [← Int.mul_assoc S 3 S, Int.mul_comm S 3, Int.mul_assoc]
            _ = (3 * (S * S)) * b2 := Int.mul_comm _ _
            _ = (S * S * 3) * b2 := by rw [Int.mul_comm 3 (S * S)]
            _ = S * S * (3 * b2) := Int.mul_assoc _ _ _
        have q2 : b1 * S * (3 * S) = S * S * (3 * b1) := by
          calc b1 * S * (3 * S) = b1 * (S * (3 * S)) := Int.mul_assoc _ _ _
            _ = b1 * (3 * (S * S)) := by rw [← Int.mul_assoc S 3 S, Int.mul_comm S 3, Int.mul_assoc]
            _ = (3 * (S * S)) * b1 := Int.mul_comm _ _
            _ = (S * S * 3) * b1 := by rw [Int.mul_comm 3 (S * S)]
            _ = S * S * (3 * b1) := Int.mul_assoc _ _ _
        have q3 : b2 * S * (4 * a) = a * b2 * (4 * S) := by
          calc b2 * S * (4 * a) = (b2 * S * 4) * a := (Int.mul_assoc _ _ _).symm
            _ = a * (b2 * S * 4) := Int.mul_comm _ _
            _ = a * (b2 * (4 * S)) := by rw [Int.mul_assoc b2 S 4, Int.mul_comm S 4]
            _ = a * b2 * (4 * S) := (Int.mul_assoc _ _ _).symm
        have q4 : b1 * S * (4 * a) = a * b1 * (4 * S) := by
          calc b1 * S * (4 * a) = (b1 * S * 4) * a := (Int.mul_assoc _ _ _).symm
            _ = a * (b1 * S * 4) := Int.mul_comm _ _
            _ = a * (b1 * (4 * S)) := by rw [Int.mul_assoc b1 S 4, Int.mul_comm S 4]
            _ = a * b1 * (4 * S) := (Int.mul_assoc _ _ _).symm
        omega
      omega
    have hpos : 0 < (b2 - b1) * S * (3 * S - 4 * a) :=
      Int.mul_pos (Int.mul_pos (by omega) hS) (by omega)
    omega
  · have e1 : 4 * u - 4 * S = 4 * (u - S) := (Int.mul_sub 4 u S).symm
    rw [e1, ← Int.mul_assoc, Int.mul_comm (u - S) 4, Int.mul_assoc]
  · have hsq : 0 ≤ (u - S) * (u - S) := by
      rcases Int.le_total 0 (u - S) with h | h
      · exact Int.mul_nonneg h h
      · have hn : 0 ≤ -(u - S) := by omega
        have hp : 0 ≤ (-(u - S)) * (-(u - S)) := Int.mul_nonneg hn hn
        rw [Int.neg_mul_neg] at hp
        exact hp
    exact Int.mul_nonneg (by omega) hsq

end ThreeGap
