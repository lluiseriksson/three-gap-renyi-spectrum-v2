/-
  ThreeGap/ContinuedFractions.lean
  Direct continued-fraction continuants, Three-Gap wave conservation & variance
  derivation, and refined Class 2.1 continued-fraction tail bounds (212 & 112).
  Standalone Lean 4.36.0, zero external imports, zero Classical.choice.
-/

namespace ThreeGap

/-- Concrete numerator/denominator convergent step on `(h_{n-1}, h_n, k_{n-1}, k_n)`. -/
def convStep (s : Int × Int × Int × Int) (q : Int) : Int × Int × Int × Int :=
  (s.2.1, q * s.2.1 + s.1, s.2.2.2, q * s.2.2.2 + s.2.2.1)

/-- Run convergent recurrence over a list of partial quotients starting from `(1,0,0,1)`. -/
def runConv : List Int → Int × Int × Int × Int
  | [] => (1, 0, 0, 1)
  | q :: qs => convStep (runConv qs) q

/-- Determinant `h_n * k_{n-1} - h_{n-1} * k_n` of a convergent state. -/
def convDet (s : Int × Int × Int × Int) : Int :=
  s.2.1 * s.2.2.1 - s.1 * s.2.2.2

/-- Thm 01 (Direct): Exact Cassini determinant flip under a continued-fraction step
    and concrete verification on Fibonacci, Pell, and Markov `[2,2,1,1]` convergents. -/
theorem thm01_cassini_step_and_concrete_convergents (s : Int × Int × Int × Int) (q : Int) :
    convDet (convStep s q) = -convDet s ∧
    runConv [1, 1, 1, 1, 1, 1] = (5, 8, 8, 13) ∧
    runConv [2, 2, 2, 2, 2] = (12, 29, 29, 70) ∧
    runConv [2, 2, 1, 1, 2, 2, 1, 1] = (44, 105, 75, 179) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rcases s with ⟨h0, h1, k0, k1⟩
  simp only [convDet, convStep]
  have e1 : (q * h1 + h0) * k1 = q * h1 * k1 + h0 * k1 := Int.add_mul _ _ _
  have e2 : h1 * (q * k1 + k0) = h1 * (q * k1) + h1 * k0 := Int.mul_add _ _ _
  have e3 : q * h1 * k1 = h1 * (q * k1) := by
    rw [Int.mul_comm q h1, Int.mul_assoc]
  omega

/-- Thm 02 (Direct): Three-Gap wave conservation — total gap count equals `m + 1`
    and sum of gap lengths weighted by multiplicities equals `k_n * eps_n + k_{n-1} * eps_{n+1}`
    (which equals `1` by the fundamental identity). -/
theorem thm02_three_gap_wave_conservation (kn km1 i j en en1 : Int) :
    ((kn - j) + j + (km1 + i * kn + j) = km1 + (i + 1) * kn + j) ∧
    ((kn - j) * (en - i * en1) + j * (en - (i + 1) * en1) + (km1 + i * kn + j) * en1
      = kn * en + km1 * en1) := by
  constructor
  · have e1 : (i + 1) * kn = i * kn + kn := by rw [Int.add_mul, Int.one_mul]
    omega
  · have e1 : (kn - j) * (en - i * en1) = kn * en - kn * (i * en1) - j * en + j * (i * en1) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have e2 : j * (en - (i + 1) * en1) = j * en - j * (i * en1) - j * en1 := by
      have h1 : (i + 1) * en1 = i * en1 + en1 := by rw [Int.add_mul, Int.one_mul]
      rw [h1, Int.mul_sub, Int.mul_add]
      omega
    have e3 : (km1 + i * kn + j) * en1 = km1 * en1 + (i * kn) * en1 + j * en1 := by
      rw [Int.add_mul, Int.add_mul]
    have e4 : kn * (i * en1) = (i * kn) * en1 := by
      calc kn * (i * en1) = (kn * i) * en1 := (Int.mul_assoc _ _ _).symm
        _ = (i * kn) * en1 := by rw [Int.mul_comm kn i]
    omega

/-- Helper: exact quadratic identity for `(u + S + x) * ((S - x)v^2 + x(v - a)^2 + (u + x)a^2) - (Sv + au)^2`. -/
private theorem variance_quad_core (a u v x S : Int) :
    (u + S + x) * ((S - x) * v * v + x * (v - a) * (v - a) + (u + x) * a * a) -
      (S * v + a * u) * (S * v + a * u) =
    S * u * (v - a) * (v - a) +
      (a * a * (2 * S + 3 * u) - 2 * a * v * (S + u) + S * v * v) * x -
      2 * a * (v - a) * x * x := by
  -- Step 1: reduce inner sum M = S*v*v + u*a*a + 2*a*(a - v)*x
  have hsq : (v - a) * (v - a) = v * v - 2 * (a * v) + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : v * a = a * v := Int.mul_comm v a
    have c2 : 2 * (a * v) = a * v + a * v := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    omega
  have hM : (S - x) * v * v + x * (v - a) * (v - a) + (u + x) * a * a =
            (S * v * v + u * a * a) + 2 * a * (a - v) * x := by
    have p1 : (S - x) * v * v = S * v * v - x * (v * v) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc x v v]
    have p2 : x * (v - a) * (v - a) = x * (v * v) - 2 * (x * (a * v)) + x * (a * a) := by
      rw [Int.mul_assoc x (v - a) (v - a), hsq, Int.mul_add, Int.mul_sub]
      have q : x * (2 * (a * v)) = 2 * (x * (a * v)) := by
        rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
      omega
    have p3 : (u + x) * a * a = u * a * a + x * (a * a) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc x a a]
    have p4 : 2 * a * (a - v) * x = 2 * (x * (a * a)) - 2 * (x * (a * v)) := by
      rw [Int.mul_sub, Int.sub_mul]
      have q1 : 2 * a * a * x = 2 * (x * (a * a)) := by
        calc 2 * a * a * x = 2 * (a * a) * x := by rw [Int.mul_assoc 2 a a]
          _ = 2 * ((a * a) * x) := Int.mul_assoc _ _ _
          _ = 2 * (x * (a * a)) := by rw [Int.mul_comm (a * a) x]
      have q2 : 2 * a * v * x = 2 * (x * (a * v)) := by
        calc 2 * a * v * x = 2 * (a * v) * x := by rw [Int.mul_assoc 2 a v]
          _ = 2 * ((a * v) * x) := Int.mul_assoc _ _ _
          _ = 2 * (x * (a * v)) := by rw [Int.mul_comm (a * v) x]
      omega
    have p5 : 2 * (x * (a * a)) = x * (a * a) + x * (a * a) := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    omega
  rw [hM]
  -- Step 2: expand (u + S + x) * (A + B*x) = (u+S)*A + (A + (u+S)*B)*x + B*x^2
  have hExp : (u + S + x) * ((S * v * v + u * a * a) + 2 * a * (a - v) * x) =
      (u + S) * (S * v * v + u * a * a) +
      ((S * v * v + u * a * a) + (u + S) * (2 * a * (a - v))) * x +
      (2 * a * (a - v)) * (x * x) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : (u + S) * (2 * a * (a - v) * x) = ((u + S) * (2 * a * (a - v))) * x :=
      (Int.mul_assoc _ _ _).symm
    have e2 : x * (S * v * v + u * a * a) = (S * v * v + u * a * a) * x := Int.mul_comm _ _
    have e3 : x * (2 * a * (a - v) * x) = (2 * a * (a - v)) * (x * x) := by
      calc x * (2 * a * (a - v) * x) = (x * (2 * a * (a - v))) * x := (Int.mul_assoc _ _ _).symm
        _ = ((2 * a * (a - v)) * x) * x := by rw [Int.mul_comm x _]
        _ = (2 * a * (a - v)) * (x * x) := Int.mul_assoc _ _ _
    have e4 : ((S * v * v + u * a * a) + (u + S) * (2 * a * (a - v))) * x =
              (S * v * v + u * a * a) * x + (u + S) * (2 * a * (a - v)) * x := Int.add_mul _ _ _
    omega
  rw [hExp]
  -- Step 3: match x^0, x^1, x^2 coefficients cleanly
  have hC0 : (u + S) * (S * v * v + u * a * a) - (S * v + a * u) * (S * v + a * u) =
             S * u * (v - a) * (v - a) := by
    have p1 : (u + S) * (S * v * v + u * a * a) =
              u * (S * v * v) + u * (u * a * a) + S * (S * v * v) + S * (u * a * a) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    have p2 : (S * v + a * u) * (S * v + a * u) =
              S * (S * v * v) + 2 * (S * u * (a * v)) + u * (u * a * a) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have q1 : S * v * (S * v) = S * (S * v * v) := by
        calc S * v * (S * v) = S * (v * (S * v)) := Int.mul_assoc _ _ _
          _ = S * ((v * S) * v) := by rw [← Int.mul_assoc v S v]
          _ = S * ((S * v) * v) := by rw [Int.mul_comm v S]
      have q2 : a * u * (a * u) = u * (u * a * a) := by
        calc a * u * (a * u) = u * a * (a * u) := by rw [Int.mul_comm a u]
          _ = u * (a * (a * u)) := Int.mul_assoc _ _ _
          _ = u * ((a * u) * a) := by rw [Int.mul_comm a (a * u), Int.mul_assoc, Int.mul_comm u a]
          _ = u * (u * a * a) := by rw [Int.mul_comm a u]
      have q3 : S * v * (a * u) = S * u * (a * v) := by
        calc S * v * (a * u) = S * (v * (a * u)) := Int.mul_assoc _ _ _
          _ = S * ((a * u) * v) := by rw [Int.mul_comm v (a * u)]
          _ = S * ((u * a) * v) := by rw [Int.mul_comm a u]
          _ = S * (u * (a * v)) := by rw [Int.mul_assoc u a v]
          _ = S * u * (a * v) := (Int.mul_assoc S u (a * v)).symm
      have q4 : a * u * (S * v) = S * u * (a * v) := by
        rw [Int.mul_comm (a * u) (S * v), q3]
      have q5 : 2 * (S * u * (a * v)) = S * u * (a * v) + S * u * (a * v) := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      omega
    have p3 : S * u * (v - a) * (v - a) =
              u * (S * v * v) - 2 * (S * u * (a * v)) + S * (u * a * a) := by
      rw [Int.mul_assoc (S * u) (v - a) (v - a), hsq, Int.mul_add, Int.mul_sub]
      have r1 : S * u * (v * v) = u * (S * v * v) := by
        calc S * u * (v * v) = u * S * (v * v) := by rw [Int.mul_comm S u]
          _ = u * (S * (v * v)) := Int.mul_assoc _ _ _
          _ = u * (S * v * v) := by rw [← Int.mul_assoc S v v]
      have r2 : S * u * (2 * (a * v)) = 2 * (S * u * (a * v)) := by
        rw [← Int.mul_assoc, Int.mul_comm (S * u) 2, Int.mul_assoc]
      have r3 : S * u * (a * a) = S * (u * a * a) := by
        rw [Int.mul_assoc S u (a * a), ← Int.mul_assoc u a a]
      omega
    omega
  have hC1 : (S * v * v + u * a * a) + (u + S) * (2 * a * (a - v)) =
             a * a * (2 * S + 3 * u) - 2 * a * v * (S + u) + S * v * v := by
    have p1 : (u + S) * (2 * a * (a - v)) = (u + S) * (2 * (a * a)) - (u + S) * (2 * a * v) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_assoc 2 a a]
    have p2 : (u + S) * (2 * (a * a)) = 2 * (a * a * S) + 2 * (a * a * u) := by
      rw [Int.add_mul]
      have q1 : u * (2 * (a * a)) = 2 * (a * a * u) := by
        rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc, Int.mul_comm u (a * a)]
      have q2 : S * (2 * (a * a)) = 2 * (a * a * S) := by
        rw [← Int.mul_assoc, Int.mul_comm S 2, Int.mul_assoc, Int.mul_comm S (a * a)]
      omega
    have p3 : (u + S) * (2 * a * v) = 2 * a * v * (S + u) := by
      rw [Int.mul_comm (u + S) (2 * a * v), Int.add_comm u S]
    have p4 : a * a * (2 * S + 3 * u) = 2 * (a * a * S) + 3 * (a * a * u) := by
      rw [Int.mul_add]
      have q1 : a * a * (2 * S) = 2 * (a * a * S) := by
        rw [← Int.mul_assoc, Int.mul_comm (a * a) 2, Int.mul_assoc]
      have q2 : a * a * (3 * u) = 3 * (a * a * u) := by
        rw [← Int.mul_assoc, Int.mul_comm (a * a) 3, Int.mul_assoc]
      omega
    have p5 : u * a * a = a * a * u := by
      rw [Int.mul_assoc u a a, Int.mul_comm u (a * a)]
    have p6 : 3 * (a * a * u) = 2 * (a * a * u) + a * a * u := by
      rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul]
    omega
  have hC2 : (2 * a * (a - v)) * (x * x) = -(2 * a * (v - a) * x * x) := by
    have e1 : a - v = -(v - a) := by omega
    rw [e1, Int.mul_neg, Int.neg_mul, Int.mul_assoc (2 * a * (v - a)) x x]
  rw [hC1, hC2]
  omega

/-- Thm 03 (Direct): Exact derivation of the concave quadratic formula for Three-Gap
    variance directly from `(m+1) sum p_r^2 - 1` (homogenized with scale `S`). -/
theorem thm03_direct_variance_quadratic_derivation (a b i x S : Int) :
    let s := b + i * S
    let B := S - i * a
    let T := s + S + x
    let D := S * S + a * b
    T * ((S - x) * B * B + x * (B - a) * (B - a) + (s + x) * a * a) - D * D =
    S * s * (B - a) * (B - a) +
      (a * a * (2 * S + 3 * s) - 2 * a * B * (S + s) + S * B * B) * x -
      2 * a * (B - a) * x * x := by
  dsimp only
  have hD : S * S + a * b = S * (S - i * a) + a * (b + i * S) := by
    have e1 : S * (S - i * a) = S * S - S * (i * a) := Int.mul_sub _ _ _
    have e2 : a * (b + i * S) = a * b + a * (i * S) := Int.mul_add _ _ _
    have e3 : S * (i * a) = a * (i * S) := by
      calc S * (i * a) = (S * i) * a := (Int.mul_assoc S i a).symm
        _ = (i * S) * a := by rw [Int.mul_comm S i]
        _ = a * (i * S) := Int.mul_comm _ _
    omega
  rw [hD]
  exact variance_quad_core a (b + i * S) (S - i * a) x S

/-- Thm 04 (Direct): Complete refined Class 2.1 continued-fraction tail bounds
    (all 5 classical transition bounds plus the v2 fine dichotomy bound
    `(2,1,2) => beta_{n+1} > 7/10`, paired with `(2,1,1) => alpha_n < 7/18`). -/
theorem thm04_cf_class21_refined_tail_bounds
    (x S : Int) :
    -- (1) x < S and c in {1,2} => 1/(c+x) > 1/3
    (x < S → 3 * S > 2 * S + x) ∧
    -- (2) x > S/3 => 1/(1+x) < 3/4
    (3 * x > S → 4 * S < 3 * (S + x)) ∧
    -- (3) x < 3S/4 => 1/(1+x) > 4/7
    (4 * x < 3 * S → 7 * S > 4 * (S + x)) ∧
    -- (4) x > S/3 => 1/(2+x) < 3/7
    (3 * x > S → 7 * S < 3 * (2 * S + x)) ∧
    -- (5) Case 2.1-B (2,1,1): alpha_{n+1} > 4S/7 => alpha_n = 1/(2+alpha_{n+1}) < 7/18
    (7 * x > 4 * S → 18 * S < 7 * (2 * S + x)) ∧
    -- (6) Case 2.1-A (2,1,2): beta_n < 3S/7 => beta_{n+1} = 1/(1 + beta_n) > 7/10
    (7 * x < 3 * S → 10 * S > 7 * (S + x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> omega

end ThreeGap
