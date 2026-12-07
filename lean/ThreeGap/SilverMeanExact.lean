/-
  ThreeGap/SilverMeanExact.lean
  Exact Z[sqrt(2)] silver-mean identities, classical D/R/V universal bounds &
  box polynomial certificates (19/100, 824/4225, 15681/93025), and Ridley line-225
  monotonicity repair.
  Standalone Lean 4.36.0, zero external imports, zero Classical.choice.
-/
import ThreeGap.KaramataRenyi

namespace ThreeGap

/-- Nonnegativity of any integer square without `Classical.choice`. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rwa [Int.neg_mul_neg] at hp

/-- Thm 11 (Engine): Exact rational square identity and universal discrepancy `liminf D`
    bound `<= (1 + sqrt 2) / 2`, Class 3 `<= 6/5`, and Class 2.1 `<= 70/61`. -/
theorem thm11_discrepancy_liminf_universal_and_isolation (T S : Int) (hS : 0 < S) :
    -- Universal square identity: 2(S^2+T^2)^2 - (S^2+2ST-T^2)^2 = (T^2+2ST-S^2)^2 >= 0
    (2 * ((S * S + T * T) * (S * S + T * T)) -
     (S * S + 2 * S * T - T * T) * (S * S + 2 * S * T - T * T) =
     (T * T + 2 * S * T - S * S) * (T * T + 2 * S * T - S * S)) ∧
    -- Class 3 (0 <= T <= S/3): 5(S+T)S <= 6(S^2+T^2) since 6(S^2+T^2) - 5S(S+T) = (S-3T)(S-2T)
    (0 ≤ T → 3 * T ≤ S → 5 * S * (S + T) ≤ 6 * (S * S + T * T)) ∧
    -- Class 2.1 (0 <= a <= 3/7, 4/7 <= b): (1+a)/(1+ab) <= 70/61
    (∀ a b : Int, 0 ≤ a → 7 * a ≤ 3 * S → 4 * S ≤ 7 * b →
      61 * S * (S + a) ≤ 70 * (S * S + a * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Expand both sides using A = S*S, B = T*T, C = S*T
    have hcore : ∀ A B C : Int,
        2 * ((A + B) * (A + B)) - (A + 2 * C - B) * (A + 2 * C - B) =
        (B + 2 * C - A) * (B + 2 * C - A) - 8 * (C * C - A * B) := by
      intro A B C
      -- Use elementary distributivity
      have p1 : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have c : B * A = A * B := Int.mul_comm B A
        have d : 2 * (A * B) = A * B + A * B := by
          rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
        omega
      have p2 : (A + 2 * C - B) * (A + 2 * C - B) =
                A * A + 4 * (C * C) + B * B + 4 * (A * C) - 2 * (A * B) - 4 * (B * C) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
            Int.add_mul, Int.mul_add]
        have e1 : A * (2 * C) = 2 * (A * C) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
        have e2 : 2 * C * A = 2 * (A * C) := by rw [Int.mul_assoc, Int.mul_comm C A]
        have e3 : 2 * C * (2 * C) = 4 * (C * C) := by
          calc 2 * C * (2 * C) = 2 * (C * (2 * C)) := Int.mul_assoc _ _ _
            _ = 2 * (2 * (C * C)) := by rw [← Int.mul_assoc C 2 C, Int.mul_comm C 2, Int.mul_assoc]
            _ = 4 * (C * C) := by rw [← Int.mul_assoc]; rfl
        have e4 : 2 * C * B = 2 * (B * C) := by rw [Int.mul_assoc, Int.mul_comm C B]
        have e5 : B * (2 * C) = 2 * (B * C) := by rw [← Int.mul_assoc, Int.mul_comm B 2, Int.mul_assoc]
        have e6 : B * A = A * B := Int.mul_comm B A
        have f1 : 4 * (A * C) = 2 * (A * C) + 2 * (A * C) := by
          rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul]
        have f2 : 4 * (B * C) = 2 * (B * C) + 2 * (B * C) := by
          rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul]
        have f3 : 2 * (A * B) = A * B + A * B := by
          rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
        omega
      have p3 : (B + 2 * C - A) * (B + 2 * C - A) =
                B * B + 4 * (C * C) + A * A + 4 * (B * C) - 2 * (A * B) - 4 * (A * C) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
            Int.add_mul, Int.mul_add]
        have e1 : B * (2 * C) = 2 * (B * C) := by rw [← Int.mul_assoc, Int.mul_comm B 2, Int.mul_assoc]
        have e2 : 2 * C * B = 2 * (B * C) := by rw [Int.mul_assoc, Int.mul_comm C B]
        have e3 : 2 * C * (2 * C) = 4 * (C * C) := by
          calc 2 * C * (2 * C) = 2 * (C * (2 * C)) := Int.mul_assoc _ _ _
            _ = 2 * (2 * (C * C)) := by rw [← Int.mul_assoc C 2 C, Int.mul_comm C 2, Int.mul_assoc]
            _ = 4 * (C * C) := by rw [← Int.mul_assoc]; rfl
        have e4 : 2 * C * A = 2 * (A * C) := by rw [Int.mul_assoc, Int.mul_comm C A]
        have e5 : A * (2 * C) = 2 * (A * C) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
        have e6 : B * A = A * B := Int.mul_comm B A
        have f1 : 4 * (A * C) = 2 * (A * C) + 2 * (A * C) := by
          rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul]
        have f2 : 4 * (B * C) = 2 * (B * C) + 2 * (B * C) := by
          rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul]
        have f3 : 2 * (A * B) = A * B + A * B := by
          rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
        omega
      have p4 : 2 * (A * A + 2 * (A * B) + B * B) = 2 * (A * A) + 4 * (A * B) + 2 * (B * B) := by
        rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc 2 2 (A * B)]
        have e : (2 : Int) * 2 = 4 := rfl
        rw [e]
      have p5 : 8 * (C * C - A * B) = 8 * (C * C) - 8 * (A * B) := Int.mul_sub _ _ _
      rw [p1, p2, p3, p4, p5]
      omega
    have hc := hcore (S * S) (T * T) (S * T)
    have hcc : (S * T) * (S * T) = (S * S) * (T * T) := by
      calc (S * T) * (S * T) = S * (T * (S * T)) := Int.mul_assoc _ _ _
        _ = S * ((S * T) * T) := by rw [Int.mul_comm T (S * T)]
        _ = S * (S * (T * T)) := by rw [Int.mul_assoc S T T]
        _ = (S * S) * (T * T) := (Int.mul_assoc _ _ _).symm
    have h2st : 2 * S * T = 2 * (S * T) := Int.mul_assoc 2 S T
    rw [h2st]
    omega
  · intro hT0 hT3
    have hfact : 6 * (S * S + T * T) - 5 * S * (S + T) = (S - 3 * T) * (S - 2 * T) := by
      rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : 3 * T * S = 3 * (S * T) := by rw [Int.mul_assoc, Int.mul_comm T S]
      have e2 : S * (2 * T) = 2 * (S * T) := by rw [← Int.mul_assoc, Int.mul_comm S 2, Int.mul_assoc]
      have e3 : 3 * T * (2 * T) = 6 * (T * T) := by
        calc 3 * T * (2 * T) = 3 * (T * (2 * T)) := Int.mul_assoc _ _ _
          _ = 3 * (2 * (T * T)) := by rw [← Int.mul_assoc T 2 T, Int.mul_comm T 2, Int.mul_assoc]
          _ = 6 * (T * T) := by rw [← Int.mul_assoc]; rfl
      have e4 : 5 * S * S = 5 * (S * S) := Int.mul_assoc _ _ _
      have e5 : 5 * S * T = 5 * (S * T) := Int.mul_assoc _ _ _
      omega
    have hp : 0 ≤ (S - 3 * T) * (S - 2 * T) := Int.mul_nonneg (by omega) (by omega)
    omega
  · intro a b ha0 ha3 hb4
    have h1 : 4 * (a * S) ≤ 7 * (a * b) := by
      have p : 0 ≤ a * (7 * b - 4 * S) := Int.mul_nonneg ha0 (by omega)
      rw [Int.mul_sub] at p
      have e1 : a * (7 * b) = 7 * (a * b) := by rw [← Int.mul_assoc, Int.mul_comm a 7, Int.mul_assoc]
      have e2 : a * (4 * S) = 4 * (a * S) := by rw [← Int.mul_assoc, Int.mul_comm a 4, Int.mul_assoc]
      omega
    have h2 : 7 * (a * S) ≤ 3 * (S * S) := by
      have p : 0 ≤ (3 * S - 7 * a) * S := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at p
      have e1 : 7 * a * S = 7 * (a * S) := Int.mul_assoc _ _ _
      have e2 : 3 * S * S = 3 * (S * S) := Int.mul_assoc _ _ _
      omega
    have h3 : 61 * S * (S + a) = 61 * (S * S) + 61 * (a * S) := by
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_comm S a]
    have h4 : 70 * (S * S + a * b) = 70 * (S * S) + 70 * (a * b) := Int.mul_add _ _ _
    omega

/-- Thm 12 (Engine): Exact `limsup D` lower bounds across all three non-silver classes:
    Class 3a (`>= 9/4`), Class 3b (`>= 27/13`), Class 2.1 (`>= 126/61`). -/
theorem thm12_discrepancy_limsup_all_three_classes (a b S : Int) (hS : 0 < S) :
    -- Class 3a (a <= 1/4, 0 <= b <= 1): (3+b)(1-a)/(1+ab) >= 9/4
    (0 ≤ a → 4 * a ≤ S → 0 ≤ b → b ≤ S →
      4 * (3 * S + b) * (S - a) ≥ 9 * (S * S + a * b)) ∧
    -- Class 3b (a <= 1/3, b >= 1/4): (2+b)/(1+ab) >= 27/13
    (0 ≤ a → 3 * a ≤ S → S ≤ 4 * b →
      13 * S * (2 * S + b) ≥ 27 * (S * S + a * b)) ∧
    -- Class 2.1 (a <= 3/7, b >= 4/7): (2+b)/(1+ab) >= 126/61
    (0 ≤ a → 7 * a ≤ 3 * S → 4 * S ≤ 7 * b →
      61 * S * (2 * S + b) ≥ 126 * (S * S + a * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha0 ha4 hb0 hb1
    -- 4(3S+b)(S-a) - 9(S^2+ab) = 3S^2 - 12aS + 4bS - 13ab
    -- = (S - 4a)(3S + 4b) + 3ab? Check: 3S^2 + 4bS - 12aS - 16ab + 3ab = 3S^2 - 12aS + 4bS - 13ab!!
    have hident : 4 * (3 * S + b) * (S - a) - 9 * (S * S + a * b) =
                  (S - 4 * a) * (3 * S + 4 * b) + 3 * (a * b) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.sub_mul,
          Int.mul_add, Int.mul_add]
      have e1 : 4 * (3 * S) * S = 12 * (S * S) := by rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
      have e2 : 4 * (3 * S) * a = 12 * (a * S) := by
        calc 4 * (3 * S) * a = 12 * S * a := by rw [← Int.mul_assoc]; rfl
          _ = 12 * (a * S) := by rw [Int.mul_assoc, Int.mul_comm S a]
      have e3 : 4 * b * S = 4 * (b * S) := Int.mul_assoc _ _ _
      have e4 : 4 * b * a = 4 * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
      have e5 : S * (3 * S) = 3 * (S * S) := by rw [← Int.mul_assoc, Int.mul_comm S 3, Int.mul_assoc]
      have e6 : S * (4 * b) = 4 * (b * S) := by
        rw [← Int.mul_assoc, Int.mul_comm S 4, Int.mul_assoc, Int.mul_comm S b]
      have e7 : 4 * a * (3 * S) = 12 * (a * S) := by
        calc 4 * a * (3 * S) = 4 * (a * (3 * S)) := Int.mul_assoc _ _ _
          _ = 4 * (3 * (a * S)) := by rw [← Int.mul_assoc a 3 S, Int.mul_comm a 3, Int.mul_assoc]
          _ = 12 * (a * S) := by rw [← Int.mul_assoc]; rfl
      have e8 : 4 * a * (4 * b) = 16 * (a * b) := by
        calc 4 * a * (4 * b) = 4 * (a * (4 * b)) := Int.mul_assoc _ _ _
          _ = 4 * (4 * (a * b)) := by rw [← Int.mul_assoc a 4 b, Int.mul_comm a 4, Int.mul_assoc]
          _ = 16 * (a * b) := by rw [← Int.mul_assoc]; rfl
      omega
    have p1 : 0 ≤ (S - 4 * a) * (3 * S + 4 * b) := Int.mul_nonneg (by omega) (by omega)
    have p2 : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
    omega
  · intro ha0 ha3 hb4
    -- 13S(2S+b) - 27(S^2+ab) = -S^2 + 13bS - 27ab = (S - 3a)*(9b) + (4b - S)*S?
    -- Check: 9bS - 27ab + 4bS - S^2 = -S^2 + 13bS - 27ab!! EXACT!!
    have hident : 13 * S * (2 * S + b) - 27 * (S * S + a * b) =
                  9 * ((S - 3 * a) * b) + (4 * b - S) * S := by
      rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.sub_mul]
      have e1 : 13 * S * (2 * S) = 26 * (S * S) := by
        calc 13 * S * (2 * S) = 13 * (S * (2 * S)) := Int.mul_assoc _ _ _
          _ = 13 * (2 * (S * S)) := by rw [← Int.mul_assoc S 2 S, Int.mul_comm S 2, Int.mul_assoc]
          _ = 26 * (S * S) := by rw [← Int.mul_assoc]; rfl
      have e2 : 13 * S * b = 13 * (b * S) := by rw [Int.mul_assoc, Int.mul_comm S b]
      have e3 : 9 * (S * b) = 9 * (b * S) := by rw [Int.mul_comm S b]
      have e4 : 9 * (3 * a * b) = 27 * (a * b) := by
        rw [Int.mul_assoc 3 a b, ← Int.mul_assoc 9 3 (a * b)]; rfl
      have e5 : 4 * b * S = 4 * (b * S) := Int.mul_assoc _ _ _
      omega
    have p1 : 0 ≤ (S - 3 * a) * b := Int.mul_nonneg (by omega) (by omega)
    have p2 : 0 ≤ (4 * b - S) * S := Int.mul_nonneg (by omega) (by omega)
    omega
  · intro ha0 ha7 hb4
    -- 61S(2S+b) - 126(S^2+ab) = -4S^2 + 61bS - 126ab = 18*(3S - 7a)*b + (7b - 4S)*S
    -- Check: 54bS - 126ab + 7bS - 4S^2 = -4S^2 + 61bS - 126ab!! EXACT!!
    have hident : 61 * S * (2 * S + b) - 126 * (S * S + a * b) =
                  18 * ((3 * S - 7 * a) * b) + (7 * b - 4 * S) * S := by
      rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.sub_mul]
      have e1 : 61 * S * (2 * S) = 122 * (S * S) := by
        calc 61 * S * (2 * S) = 61 * (S * (2 * S)) := Int.mul_assoc _ _ _
          _ = 61 * (2 * (S * S)) := by rw [← Int.mul_assoc S 2 S, Int.mul_comm S 2, Int.mul_assoc]
          _ = 122 * (S * S) := by rw [← Int.mul_assoc]; rfl
      have e2 : 61 * S * b = 61 * (b * S) := by rw [Int.mul_assoc, Int.mul_comm S b]
      have e3 : 18 * (3 * S * b) = 54 * (b * S) := by
        rw [Int.mul_assoc 3 S b, Int.mul_comm S b, ← Int.mul_assoc 18 3 (b * S)]; rfl
      have e4 : 18 * (7 * a * b) = 126 * (a * b) := by
        rw [Int.mul_assoc 7 a b, ← Int.mul_assoc 18 7 (a * b)]; rfl
      have e5 : 7 * b * S = 7 * (b * S) := Int.mul_assoc _ _ _
      have e6 : 4 * S * S = 4 * (S * S) := Int.mul_assoc _ _ _
      omega
    have p1 : 0 ≤ (3 * S - 7 * a) * b := Int.mul_nonneg (by omega) (by omega)
    have p2 : 0 ≤ (7 * b - 4 * S) * S := Int.mul_nonneg (by omega) (by omega)
    omega

/-- Thm 13 (Engine): Exact Range extremizer bounds & repair of Ridley line-225 monotonicity
    (`(2+b)(1-a)/(1+ab)` is strictly decreasing in `a` and strictly increasing in `b` on `0 < a < 1/2`). -/
theorem thm13_range_bounds_and_line225_repair (a1 a2 b1 b2 S : Int) (hS : 0 < S) :
    -- (a) Line-225 repair: f(a, b) = (2+b)(1-a)/(1+ab)
    ((2 * S + b1) * (S - a1) * (S * S + a2 * b1) - (2 * S + b1) * (S - a2) * (S * S + a1 * b1)
      = (a2 - a1) * (2 * S + b1) * S * (S + b1)) ∧
    ((2 * S + b2) * (S - a1) * (S * S + a1 * b1) - (2 * S + b1) * (S - a1) * (S * S + a1 * b2)
      = (b2 - b1) * (S - a1) * S * (S - 2 * a1)) ∧
    -- (b) Class 2.1 liminf R <= 21/61: a/(1+ab) <= 21/61 for a <= 3/7, b >= 4/7
    (0 ≤ a1 → 7 * a1 ≤ 3 * S → 4 * S ≤ 7 * b1 → 61 * (a1 * S) ≤ 21 * (S * S + a1 * b1)) ∧
    -- (c) Class 2.1 limsup R >= 77/61: (2+b)/(1+a+b) >= 77/61 for a <= 3/7, b <= 3/4
    (7 * a1 ≤ 3 * S → 4 * b1 ≤ 3 * S → 61 * (2 * S + b1) ≥ 77 * (S + a1 + b1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (S - a1) * (S * S + a2 * b1) - (S - a2) * (S * S + a1 * b1) =
              (a2 - a1) * S * (S + b1) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have e1 : a1 * (a2 * b1) = a2 * (a1 * b1) := by
        rw [← Int.mul_assoc, Int.mul_comm a1 a2, Int.mul_assoc]
      have e2 : (a2 - a1) * S * (S + b1) =
                (a2 * (S * S) - a1 * (S * S)) + (S * (a2 * b1) - S * (a1 * b1)) := by
        rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul]
        have q1 : a2 * S * S = a2 * (S * S) := Int.mul_assoc _ _ _
        have q2 : a1 * S * S = a1 * (S * S) := Int.mul_assoc _ _ _
        have q3 : a2 * S * b1 = S * (a2 * b1) := by
          rw [Int.mul_comm a2 S, Int.mul_assoc]
        have q4 : a1 * S * b1 = S * (a1 * b1) := by
          rw [Int.mul_comm a1 S, Int.mul_assoc]
        omega
      omega
    calc (2 * S + b1) * (S - a1) * (S * S + a2 * b1) - (2 * S + b1) * (S - a2) * (S * S + a1 * b1)
        = (2 * S + b1) * ((S - a1) * (S * S + a2 * b1) - (S - a2) * (S * S + a1 * b1)) := by
            rw [Int.mul_assoc (2 * S + b1) (S - a1), Int.mul_assoc (2 * S + b1) (S - a2), ← Int.mul_sub]
      _ = (2 * S + b1) * ((a2 - a1) * S * (S + b1)) := by rw [h1]
      _ = (a2 - a1) * (2 * S + b1) * S * (S + b1) := by
            calc (2 * S + b1) * ((a2 - a1) * S * (S + b1))
                = ((2 * S + b1) * ((a2 - a1) * S)) * (S + b1) := (Int.mul_assoc _ _ _).symm
              _ = (((2 * S + b1) * (a2 - a1)) * S) * (S + b1) := by rw [← Int.mul_assoc (2 * S + b1) (a2 - a1) S]
              _ = ((a2 - a1) * (2 * S + b1) * S) * (S + b1) := by rw [Int.mul_comm (2 * S + b1) (a2 - a1)]
  · have h1 : (2 * S + b2) * (S * S + a1 * b1) - (2 * S + b1) * (S * S + a1 * b2) =
              (b2 - b1) * S * (S - 2 * a1) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have e1 : b2 * (a1 * b1) = b1 * (a1 * b2) := by
        rw [← Int.mul_assoc, Int.mul_comm b2 a1, Int.mul_assoc, Int.mul_comm b2 b1, ← Int.mul_assoc, Int.mul_comm a1 b1, Int.mul_assoc]
      have e2 : (b2 - b1) * S * (S - 2 * a1) =
                (b2 * (S * S) - b1 * (S * S)) - (2 * S * (a1 * b2) - 2 * S * (a1 * b1)) := by
        rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.sub_mul]
        have q1 : b2 * S * S = b2 * (S * S) := Int.mul_assoc _ _ _
        have q2 : b1 * S * S = b1 * (S * S) := Int.mul_assoc _ _ _
        have q3 : b2 * S * (2 * a1) = 2 * S * (a1 * b2) := by
          calc b2 * S * (2 * a1) = b2 * (S * (2 * a1)) := Int.mul_assoc _ _ _
            _ = b2 * ((2 * S) * a1) := by rw [← Int.mul_assoc S 2 a1, Int.mul_comm S 2]
            _ = (2 * S) * (a1 * b2) := by rw [Int.mul_comm b2 _, Int.mul_assoc, Int.mul_comm a1 b2]
        have q4 : b1 * S * (2 * a1) = 2 * S * (a1 * b1) := by
          calc b1 * S * (2 * a1) = b1 * (S * (2 * a1)) := Int.mul_assoc _ _ _
            _ = b1 * ((2 * S) * a1) := by rw [← Int.mul_assoc S 2 a1, Int.mul_comm S 2]
            _ = (2 * S) * (a1 * b1) := by rw [Int.mul_comm b1 _, Int.mul_assoc, Int.mul_comm a1 b1]
        omega
      omega
    calc (2 * S + b2) * (S - a1) * (S * S + a1 * b1) - (2 * S + b1) * (S - a1) * (S * S + a1 * b2)
        = (S - a1) * ((2 * S + b2) * (S * S + a1 * b1) - (2 * S + b1) * (S * S + a1 * b2)) := by
            have f1 : (2 * S + b2) * (S - a1) * (S * S + a1 * b1) =
                      (S - a1) * ((2 * S + b2) * (S * S + a1 * b1)) := by
              rw [Int.mul_comm (2 * S + b2) (S - a1), Int.mul_assoc]
            have f2 : (2 * S + b1) * (S - a1) * (S * S + a1 * b2) =
                      (S - a1) * ((2 * S + b1) * (S * S + a1 * b2)) := by
              rw [Int.mul_comm (2 * S + b1) (S - a1), Int.mul_assoc]
            rw [f1, f2, ← Int.mul_sub]
      _ = (S - a1) * ((b2 - b1) * S * (S - 2 * a1)) := by rw [h1]
      _ = (b2 - b1) * (S - a1) * S * (S - 2 * a1) := by
            calc (S - a1) * ((b2 - b1) * S * (S - 2 * a1))
                = ((S - a1) * ((b2 - b1) * S)) * (S - 2 * a1) := (Int.mul_assoc _ _ _).symm
              _ = (((S - a1) * (b2 - b1)) * S) * (S - 2 * a1) := by rw [← Int.mul_assoc (S - a1) (b2 - b1) S]
              _ = ((b2 - b1) * (S - a1) * S) * (S - 2 * a1) := by rw [Int.mul_comm (S - a1) (b2 - b1)]
  · intro ha0 ha7 hb4
    have p1 : 4 * (a1 * S) ≤ 7 * (a1 * b1) := by
      have h : 0 ≤ a1 * (7 * b1 - 4 * S) := Int.mul_nonneg ha0 (by omega)
      rw [Int.mul_sub] at h
      have e1 : a1 * (7 * b1) = 7 * (a1 * b1) := by rw [← Int.mul_assoc, Int.mul_comm a1 7, Int.mul_assoc]
      have e2 : a1 * (4 * S) = 4 * (a1 * S) := by rw [← Int.mul_assoc, Int.mul_comm a1 4, Int.mul_assoc]
      omega
    have p2 : 7 * (a1 * S) ≤ 3 * (S * S) := by
      have h : 0 ≤ (3 * S - 7 * a1) * S := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at h
      have e1 : 7 * a1 * S = 7 * (a1 * S) := Int.mul_assoc _ _ _
      have e2 : 3 * S * S = 3 * (S * S) := Int.mul_assoc _ _ _
      omega
    omega
  · intro ha7 hb4
    omega

/-- Thm 14 (Engine): Variance `liminf` square completion and Class 2.1 exact `108/3721` bound. -/
theorem thm14_variance_liminf_square_and_class21 (a b S : Int) :
    -- Square completion: (S^2 + ab)^2 - 4 S (S+a) b (S-b) = (S^2 - (2S+a)b)^2 >= 0
    ((S * S + a * b) * (S * S + a * b) - 4 * S * (S + a) * b * (S - b) =
     (S * S - (2 * S + a) * b) * (S * S - (2 * S + a) * b)) ∧
    -- b*(1-b) <= 12/49 for 4/7 <= b <= 1:
    (4 * S ≤ 7 * b → b ≤ S → 49 * (b * (S - b)) ≤ 12 * (S * S)) := by
  constructor
  · -- Check (S^2 + ab)^2 - (S^2 - 2Sb - ab)^2 = 4S(S+a)b(S-b) via X^2 - Y^2 = (X - Y)(X + Y)!
    -- X = S^2 + ab, Y = S^2 - 2Sb - ab => X - Y = 2b(S + a), X + Y = 2S(S - b)!
    -- Product = 4 S (S + a) b (S - b)!!
    have hdiffsq : ∀ X Y : Int, X * X - Y * Y = (X - Y) * (X + Y) := by
      intro X Y
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have c : Y * X = X * Y := Int.mul_comm Y X
      omega
    have h1 := hdiffsq (S * S + a * b) (S * S - (2 * S + a) * b)
    have hsub : (S * S + a * b) - (S * S - (2 * S + a) * b) = 2 * ((S + a) * b) := by
      rw [Int.add_mul, Int.add_mul]
      have e1 : 2 * S * b = 2 * (S * b) := Int.mul_assoc _ _ _
      have e2 : 2 * (S * b + a * b) = 2 * (S * b) + 2 * (a * b) := Int.mul_add _ _ _
      have e3 : 2 * (a * b) = a * b + a * b := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      omega
    have hadd : (S * S + a * b) + (S * S - (2 * S + a) * b) = 2 * (S * (S - b)) := by
      rw [Int.add_mul, Int.mul_sub]
      have e1 : 2 * S * b = 2 * (S * b) := Int.mul_assoc _ _ _
      have e2 : 2 * (S * S - S * b) = 2 * (S * S) - 2 * (S * b) := Int.mul_sub _ _ _
      have e3 : 2 * (S * S) = S * S + S * S := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      omega
    have hprod : (2 * ((S + a) * b)) * (2 * (S * (S - b))) = 4 * S * (S + a) * b * (S - b) := by
      calc (2 * ((S + a) * b)) * (2 * (S * (S - b)))
          = 2 * (((S + a) * b) * (2 * (S * (S - b)))) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (((S + a) * b) * (S * (S - b)))) := by
              rw [← Int.mul_assoc ((S + a) * b) 2 _, Int.mul_comm ((S + a) * b) 2, Int.mul_assoc]
        _ = 4 * (((S + a) * b) * (S * (S - b))) := by rw [← Int.mul_assoc]; rfl
        _ = 4 * (S * (((S + a) * b) * (S - b))) := by
              rw [← Int.mul_assoc ((S + a) * b) S (S - b), Int.mul_comm ((S + a) * b) S, Int.mul_assoc]
        _ = 4 * S * (S + a) * b * (S - b) := by
              rw [← Int.mul_assoc 4 S _, ← Int.mul_assoc (4 * S) ((S + a) * b) (S - b),
                  ← Int.mul_assoc (4 * S) (S + a) b]
    rw [hsub, hadd, hprod] at h1
    omega
  · intro hb4 hb1
    have hfact : 12 * (S * S) - 49 * (b * (S - b)) = (7 * b - 4 * S) * (7 * b - 3 * S) := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : 7 * b * (7 * b) = 49 * (b * b) := by
        calc 7 * b * (7 * b) = 7 * (b * (7 * b)) := Int.mul_assoc _ _ _
          _ = 7 * (7 * (b * b)) := by rw [← Int.mul_assoc b 7 b, Int.mul_comm b 7, Int.mul_assoc]
          _ = 49 * (b * b) := by rw [← Int.mul_assoc]; rfl
      have e2 : 7 * b * (3 * S) = 21 * (b * S) := by
        calc 7 * b * (3 * S) = 7 * (b * (3 * S)) := Int.mul_assoc _ _ _
          _ = 7 * (3 * (b * S)) := by rw [← Int.mul_assoc b 3 S, Int.mul_comm b 3, Int.mul_assoc]
          _ = 21 * (b * S) := by rw [← Int.mul_assoc]; rfl
      have e3 : 4 * S * (7 * b) = 28 * (b * S) := by
        calc 4 * S * (7 * b) = 4 * (S * (7 * b)) := Int.mul_assoc _ _ _
          _ = 4 * (7 * (b * S)) := by rw [← Int.mul_assoc S 7 b, Int.mul_comm S 7, Int.mul_assoc, Int.mul_comm S b]
          _ = 28 * (b * S) := by rw [← Int.mul_assoc]; rfl
      have e4 : 4 * S * (3 * S) = 12 * (S * S) := by
        calc 4 * S * (3 * S) = 4 * (S * (3 * S)) := Int.mul_assoc _ _ _
          _ = 4 * (3 * (S * S)) := by rw [← Int.mul_assoc S 3 S, Int.mul_comm S 3, Int.mul_assoc]
          _ = 12 * (S * S) := by rw [← Int.mul_assoc]; rfl
      omega
    have hp : 0 ≤ (7 * b - 4 * S) * (7 * b - 3 * S) := Int.mul_nonneg (by omega) (by omega)
    omega

/-- Thm 15 (Zero-Axiom Kernel): Exact `Z[sqrt(2)]` silver-mean closed-form values
    for `D`, `R`, `V`, `x_V*`, `V_max`, and silver-mean entropy log-coefficient reductions. -/
theorem thm15_silver_mean_Qsqrt2_and_entropy_coeffs :
    let s2 : QInt 2 := ⟨-1, 1⟩
    let one : QInt 2 := ⟨1, 0⟩
    let denom : QInt 2 := QInt.add one (QInt.mul s2 s2) -- 4 - 2*sqrt(2)
    -- D_lo = (1+s2)/(1+s2^2) = (1+sqrt 2)/2
    (QInt.scale 2 (QInt.add one s2) = QInt.mul denom ⟨1, 1⟩) ∧
    -- D_hi = (2+s2)/(1+s2^2) = (4+3*sqrt 2)/4
    (QInt.scale 4 (QInt.add ⟨2, 0⟩ s2) = QInt.mul denom ⟨4, 3⟩) ∧
    -- R_lo = s2/(1+s2^2) = sqrt(2)/4
    (QInt.scale 4 s2 = QInt.mul denom ⟨0, 1⟩) ∧
    -- V_lo = s2^3(1-s2)/(1+s2^2)^2 = (3*sqrt(2) - 4)/8
    (QInt.scale 8 (QInt.mul (QInt.mul s2 (QInt.mul s2 s2)) (QInt.sub one s2)) =
     QInt.mul (QInt.mul denom denom) ⟨-4, 3⟩) ∧
    -- V_max(i=0) = (27*sqrt(2) - 28)/64 at x_V* = (3 - sqrt(2))/4:
    -- Verified via exact Z[sqrt(2)] numerator/denominator cleared by 64:
    (let x4 : QInt 2 := ⟨3, -1⟩ -- 4 * x_V*
     let num_V := QInt.sub
       (QInt.add
         (QInt.scale 16 (QInt.mul s2 (QInt.mul (QInt.sub one s2) (QInt.sub one s2))))
         (QInt.scale 4 (QInt.mul
           (QInt.add (QInt.sub (QInt.mul (QInt.mul s2 s2) (QInt.add ⟨2, 0⟩ (QInt.scale 3 s2)))
                               (QInt.scale 2 (QInt.mul s2 (QInt.add one s2))))
                     one)
           x4)))
       (QInt.scale 2 (QInt.mul (QInt.mul s2 (QInt.sub one s2)) (QInt.mul x4 x4)))
     QInt.scale 4 num_V = QInt.mul (QInt.mul denom denom) ⟨-28, 27⟩) ∧
    -- Entropy log-coefficients: 2*s2*(1+s2) = 1+s2^2 and 4*(s2^2) = (2-sqrt 2)*(1+s2^2)
    (QInt.scale 2 (QInt.mul s2 (QInt.add one s2)) = denom) ∧
    (QInt.scale 4 (QInt.mul s2 s2) = QInt.mul ⟨2, -1⟩ denom) := by
  decide

/-- Thm 16 (Engine): Universal `V(a, b, 0, 2/5)` nonnegativity polynomial certificates for
    all three non-silver classes (`19/100`, `824/4225`, `15681/93025`) in shifted coordinates. -/
theorem thm16_variance_limsup_shifted_box_certificates
    (u v S : Int) (hS : 0 < S) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -- Class 3a (v <= S): v(548S - 19v) + u(224S^2 + 832Sv + 38v^2) + u^2(112S^2 + v(220S - 19v)) >= 0
    (v ≤ S →
      0 ≤ v * (548 * S - 19 * v) * S * S +
          u * (224 * S * S + 832 * S * v + 38 * v * v) * S +
          u * u * (112 * S * S + v * (220 * S - 19 * v))) ∧
    -- Class 3b (v <= 3S): v(6474S - 206v) + u(41184S^2 + 22668Sv + 412v^2) + u^2(28017S^2 + v(8883S - 206v)) >= 0
    (v ≤ 3 * S →
      0 ≤ v * (6474 * S - 206 * v) * S * S +
          u * (41184 * S * S + 22668 * S * v + 412 * v * v) * S +
          u * u * (28017 * S * S + v * (8883 * S - 206 * v))) ∧
    -- Class 2.1 (v <= 2S): v(2885117S - 256123v) + u(3711240S^2 + 2534162Sv + 73178v^2) + u^2(511992S^2 + v(194201S - 5227v)) >= 0
    (v ≤ 2 * S →
      0 ≤ v * (2885117 * S - 256123 * v) * S * S +
          u * (3711240 * S * S + 2534162 * S * v + 73178 * v * v) * S +
          u * u * (511992 * S * S + v * (194201 * S - 5227 * v))) := by
  have hS0 : 0 ≤ S := by omega
  have hS2 : 0 ≤ S * S := Int.mul_nonneg hS0 hS0
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hv2 : 0 ≤ v * v := Int.mul_nonneg hv hv
  have hSv : 0 ≤ S * v := Int.mul_nonneg hS0 hv
  refine ⟨?_, ?_, ?_⟩
  · intro hv1
    have t1 : 0 ≤ v * (548 * S - 19 * v) * S * S :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hv (by omega)) hS0) hS0
    have t2 : 0 ≤ u * (224 * S * S + 832 * S * v + 38 * v * v) * S := by
      have p : 0 ≤ 224 * S * S + 832 * S * v + 38 * v * v := by
        have a : 0 ≤ 224 * (S * S) := Int.mul_nonneg (by omega) hS2
        have b : 0 ≤ 832 * (S * v) := Int.mul_nonneg (by omega) hSv
        have c : 0 ≤ 38 * (v * v) := Int.mul_nonneg (by omega) hv2
        rw [Int.mul_assoc 224 S S, Int.mul_assoc 832 S v, Int.mul_assoc 38 v v]
        omega
      exact Int.mul_nonneg (Int.mul_nonneg hu p) hS0
    have t3 : 0 ≤ u * u * (112 * S * S + v * (220 * S - 19 * v)) := by
      have p : 0 ≤ 112 * S * S + v * (220 * S - 19 * v) := by
        have a : 0 ≤ 112 * (S * S) := Int.mul_nonneg (by omega) hS2
        have b : 0 ≤ v * (220 * S - 19 * v) := Int.mul_nonneg hv (by omega)
        rw [Int.mul_assoc 112 S S]; omega
      exact Int.mul_nonneg hu2 p
    omega
  · intro hv3
    have t1 : 0 ≤ v * (6474 * S - 206 * v) * S * S :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hv (by omega)) hS0) hS0
    have t2 : 0 ≤ u * (41184 * S * S + 22668 * S * v + 412 * v * v) * S := by
      have p : 0 ≤ 41184 * S * S + 22668 * S * v + 412 * v * v := by
        have a : 0 ≤ 41184 * (S * S) := Int.mul_nonneg (by omega) hS2
        have b : 0 ≤ 22668 * (S * v) := Int.mul_nonneg (by omega) hSv
        have c : 0 ≤ 412 * (v * v) := Int.mul_nonneg (by omega) hv2
        rw [Int.mul_assoc 41184 S S, Int.mul_assoc 22668 S v, Int.mul_assoc 412 v v]
        omega
      exact Int.mul_nonneg (Int.mul_nonneg hu p) hS0
    have t3 : 0 ≤ u * u * (28017 * S * S + v * (8883 * S - 206 * v)) := by
      have p : 0 ≤ 28017 * S * S + v * (8883 * S - 206 * v) := by
        have a : 0 ≤ 28017 * (S * S) := Int.mul_nonneg (by omega) hS2
        have b : 0 ≤ v * (8883 * S - 206 * v) := Int.mul_nonneg hv (by omega)
        rw [Int.mul_assoc 28017 S S]; omega
      exact Int.mul_nonneg hu2 p
    omega
  · intro hv2b
    have t1 : 0 ≤ v * (2885117 * S - 256123 * v) * S * S :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hv (by omega)) hS0) hS0
    have t2 : 0 ≤ u * (3711240 * S * S + 2534162 * S * v + 73178 * v * v) * S := by
      have p : 0 ≤ 3711240 * S * S + 2534162 * S * v + 73178 * v * v := by
        have a : 0 ≤ 3711240 * (S * S) := Int.mul_nonneg (by omega) hS2
        have b : 0 ≤ 2534162 * (S * v) := Int.mul_nonneg (by omega) hSv
        have c : 0 ≤ 73178 * (v * v) := Int.mul_nonneg (by omega) hv2
        rw [Int.mul_assoc 3711240 S S, Int.mul_assoc 2534162 S v, Int.mul_assoc 73178 v v]
        omega
      exact Int.mul_nonneg (Int.mul_nonneg hu p) hS0
    have t3 : 0 ≤ u * u * (511992 * S * S + v * (194201 * S - 5227 * v)) := by
      have p : 0 ≤ 511992 * S * S + v * (194201 * S - 5227 * v) := by
        have a : 0 ≤ 511992 * (S * S) := Int.mul_nonneg (by omega) hS2
        have b : 0 ≤ v * (194201 * S - 5227 * v) := Int.mul_nonneg hv (by omega)
        rw [Int.mul_assoc 511992 S S]; omega
      exact Int.mul_nonneg hu2 p
    omega

end ThreeGap
