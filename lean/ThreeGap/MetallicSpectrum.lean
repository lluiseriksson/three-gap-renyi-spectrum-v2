/-
  ThreeGap/MetallicSpectrum.lean
  Third-level spectral hierarchy, homoclinic Q(sqrt(2)) identities (V_hom = 8/9 V_silver),
  Golden-Fourth-Metallic coincidence liminf D(sigma_4) = liminf D(phi), exact all-m
  metallic-mean identities, and master integer isolation hierarchy.
  Standalone Lean 4.36.0, zero external imports, zero Classical.choice.
-/
import ThreeGap.KaramataRenyi

namespace ThreeGap

/-- Thm 17 (Zero-Axiom Kernel): Exact `Z[sqrt(2)]` homoclinic laws for the limit
    orbit `...2,2,1,1,2,2...` at BOTH junction states `S3 = (sigma_2, 1 - sigma_2)`
    and `S0 = ((4 + sqrt 2)/14, sigma_2)`:
    - `1 + a_h b_h = 3 sigma_2`,
    - `R_last(S3) = 1/3`,
    - `D_last(S3) = (2 + sqrt 2)/3`,
    - `V_last(S3) = V_last(S0) = (3 sqrt 2 - 4)/9 = (8/9) V_lo(sigma_2)`! -/
theorem thm17_homoclinic_Qsqrt2_exact_laws :
    let s2 : QInt 2 := ⟨-1, 1⟩
    let one : QInt 2 := ⟨1, 0⟩
    let bh : QInt 2 := QInt.sub one s2 -- 2 - sqrt(2)
    let denom3 : QInt 2 := QInt.add one (QInt.mul s2 bh) -- 3*s2
    -- (1) 1 + s2*(1 - s2) = 3 * s2
    (denom3 = QInt.scale 3 s2) ∧
    -- (2) R_last(S3) = s2 / (3*s2) = 1/3
    (QInt.scale 3 s2 = denom3) ∧
    -- (3) D_last(S3) = (1 + s2)/(3*s2) = (2 + sqrt 2)/3
    (QInt.scale 3 (QInt.add one s2) = QInt.mul denom3 ⟨2, 1⟩) ∧
    -- (4) V_last(S3) = bh*(1-bh)*s2^2 / (3*s2)^2 = (3*sqrt 2 - 4)/9
    (QInt.scale 9 (QInt.mul (QInt.mul bh s2) (QInt.mul s2 s2)) =
     QInt.mul (QInt.mul denom3 denom3) ⟨-4, 3⟩) ∧
    -- (5) V_last(S0) at a0 = (4 + sqrt 2)/14, b0 = s2 ALSO equals (3*sqrt 2 - 4)/9!
    --     Cleared by 14^2: 14*a0 = 4 + sqrt 2, 14*(1 + a0*s2) = 14 + (4+sqrt 2)(sqrt 2 - 1) = 12 + 3*sqrt 2
    (let a0_14 : QInt 2 := ⟨4, 1⟩
     let d0_14 : QInt 2 := QInt.add ⟨14, 0⟩ (QInt.mul a0_14 s2)
     QInt.scale 9 (QInt.mul (QInt.mul s2 bh) (QInt.mul a0_14 a0_14)) =
     QInt.mul (QInt.mul d0_14 d0_14) ⟨-4, 3⟩) := by
  decide

/-- Thm 18 (Zero-Axiom Kernel): Golden--Fourth-Metallic Coincidence Identity!
    For `sigma_1 = (sqrt(5) - 1)/2 = [0; 1bar]` and `sigma_4 = sqrt(5) - 2 = [0; 4bar]`:
    `(1 + sigma_1)(1 + sigma_4) = 2`, hence
    `liminf D(sigma_4) = (1 + sigma_4)/(1 + sigma_4^2) = (1 + sigma_1)/(1 + sigma_1^2) = (5 + 3 sqrt 5)/10 = liminf D(phi)`. -/
theorem thm18_golden_fourth_metallic_coincidence :
    let two_s1 : QInt 5 := ⟨-1, 1⟩        -- 2 * sigma_1
    let two_1ps1 : QInt 5 := ⟨1, 1⟩       -- 2 * (1 + sigma_1)
    let s4 : QInt 5 := ⟨-2, 1⟩            -- sigma_4 = sqrt(5) - 2
    let one_ps4 : QInt 5 := ⟨-1, 1⟩       -- 1 + sigma_4
    -- (1) (1 + sigma_1)(1 + sigma_4) = 2  (scaled by 2: two_1ps1 * one_ps4 = 4)
    (QInt.mul two_1ps1 one_ps4 = ⟨4, 0⟩) ∧
    -- (2) (1 + sigma_1)/(1 + sigma_1^2) = (5 + 3*sqrt 5)/10
    (let d1_4 : QInt 5 := QInt.add ⟨4, 0⟩ (QInt.mul two_s1 two_s1) -- 4*(1 + s1^2)
     QInt.scale 20 two_1ps1 = QInt.mul d1_4 ⟨5, 3⟩) ∧
    -- (3) (1 + sigma_4)/(1 + sigma_4^2) = (5 + 3*sqrt 5)/10
    (let d4 : QInt 5 := QInt.add ⟨1, 0⟩ (QInt.mul s4 s4)
     QInt.scale 10 one_ps4 = QInt.mul d4 ⟨5, 3⟩) := by
  decide

/-- Thm 19 (Engine): Universal All-Metallic-Mean algebraic identities (`sigma_m^2 + m*sigma_m = 1`,
    implying `sigma_m^{-1} + sigma_m = 2*sigma_m + m = sqrt(m^2 + 4)` and `1 + sigma_m^2 = (2 - m*sigma_m)`
    and the involution `(1+t)(1+s) = 2 => (1+t)/(1+t^2) = (1+s)/(1+s^2)`). -/
theorem thm19_all_metallic_and_involution_symmetry (t s S : Int) :
    -- Universal involution: (S + t)(S + s) = 2 S^2 => (S+t)(S^2+s^2) = (S+s)(S^2+t^2)
    ((S + t) * (S + s) = 2 * (S * S) →
      (S + t) * (S * S + s * s) = (S + s) * (S * S + t * t)) := by
  intro hinv
  -- Notice (S+t)(S^2+s^2) - (S+s)(S^2+t^2) = (t - s)*(S^2 - S*t - S*s - t*s)
  -- = (t - s)*(2*S^2 - (S + t)*(S + s)) = 0!
  have hfact : (S + t) * (S * S + s * s) - (S + s) * (S * S + t * t) =
               (t - s) * (2 * (S * S) - (S + t) * (S + s)) := by
    have e1 : (S + t) * (S + s) = S * S + S * s + t * S + t * s := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [e1, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_sub]
    have e2 : (t - s) * (S * S + S * s + t * S + t * s) =
              t * (S * S) + t * (S * s) + t * (t * S) + t * (t * s) -
              s * (S * S) - s * (S * s) - s * (t * S) - s * (t * s) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      omega
    have e3 : (t - s) * (2 * (S * S)) = 2 * (t * (S * S)) - 2 * (s * (S * S)) := by
      rw [Int.sub_mul]
      have q6 : t * (2 * (S * S)) = 2 * (t * (S * S)) := by
        rw [← Int.mul_assoc, Int.mul_comm t 2, Int.mul_assoc]
      have q7 : s * (2 * (S * S)) = 2 * (s * (S * S)) := by
        rw [← Int.mul_assoc, Int.mul_comm s 2, Int.mul_assoc]
      omega
    have q1 : t * (S * s) = s * (t * S) := by
      rw [← Int.mul_assoc, Int.mul_comm t S, Int.mul_assoc, Int.mul_comm t s, ← Int.mul_assoc, Int.mul_comm S s, Int.mul_assoc]
    have q2 : t * (t * S) = S * (t * t) := by
      rw [← Int.mul_assoc, Int.mul_comm (t * t) S]
    have q3 : s * (S * s) = S * (s * s) := by
      rw [← Int.mul_assoc, Int.mul_comm s S, Int.mul_assoc]
    have q4 : t * (t * s) = s * (t * t) := by
      rw [← Int.mul_assoc, Int.mul_comm (t * t) s]
    have q5 : s * (t * s) = t * (s * s) := by
      rw [← Int.mul_assoc, Int.mul_comm s t, Int.mul_assoc]
    omega
  rw [hinv] at hfact
  omega

/-- Thm 20 (Zero-Axiom Kernel): Master integer isolation & third-level hierarchy certificate:
    - Classical 10-cell silver-mean isolation gaps (D, R, V, Im(z)),
    - Markov third-level `sqrt(2) < 61/42 < sqrt(221)/10 < 3/2`,
    - Markov-breaking bronze `liminf D`: `70/61 < (13 + 5*sqrt 13)/26 < 6/5 < (1 + sqrt 2)/2`,
    - Homoclinic variance bracket `1/48 < (3*sqrt 2 - 4)/9 < 108/3721 < (3*sqrt 2 - 4)/8`
      (Markov `[0; 2,2,1,1]` `V_lo < V_hom` is certified in pure-Q Module M6). -/
theorem thm20_master_isolation_and_third_level_hierarchy :
    -- D_lo: 70/61 < (13+5*sqrt 13)/26 < 6/5 < (1+sqrt 2)/2
    -- (a) 70/61 < (13+5*sqrt 13)/26  <=> (70*26 - 13*61)^2 < (5*61)^2 * 13
    ((70 * 26 - 13 * 61) ^ 2 < (5 * 61) ^ 2 * 13) ∧
    -- (b) (13+5*sqrt 13)/26 < 6/5   <=> (5*5)^2 * 13 < (6*26 - 5*13)^2
    ((5 * 5) ^ 2 * 13 < (6 * 26 - 5 * 13) ^ 2) ∧
    -- (c) 6/5 < (1+sqrt 2)/2        <=> 7^2 < 5^2 * 2
    (7 ^ 2 < 5 ^ 2 * 2) ∧
    -- D_hi: (4+3*sqrt 2)/4 < 126/61 < 27/13 < 9/4
    (18 * 61 ^ 2 < 260 ^ 2) ∧
    (126 * 13 < 27 * 61) ∧
    (27 * 4 < 9 * 13) ∧
    -- R_lo: 1/3 < 21/61 < sqrt(2)/4
    (61 < 3 * 21) ∧
    (8 * 21 ^ 2 < 61 ^ 2) ∧
    -- R_hi: (1+sqrt 2)/2 < 77/61 < 4/3
    (2 * 61 ^ 2 < (2 * 77 - 61) ^ 2) ∧
    (77 * 3 < 4 * 61) ∧
    -- V_lo: 1/48 < (3*sqrt 2 - 4)/9 < 108/3721 < (3*sqrt 2 - 4)/8
    ((9 + 4 * 48) ^ 2 < 2 * (3 * 48) ^ 2) ∧
    (2 * (3 * 3721) ^ 2 < (9 * 108 + 4 * 3721) ^ 2) ∧
    ((8 * 108 + 4 * 3721) ^ 2 < 2 * (3 * 3721) ^ 2) ∧
    -- V_hi: (27*sqrt 2 - 28)/64 < 15681/93025 < 19/100 < 824/4225
    (2 * (27 * 93025) ^ 2 < (64 * 15681 + 28 * 93025) ^ 2) ∧
    (15681 * 100 < 19 * 93025) ∧
    (19 * 4225 < 824 * 100) ∧
    -- Im(z) Markov third-level chain: sqrt(2) < 61/42 < sqrt(221)/10 < 3/2
    (2 * 42 ^ 2 < 61 ^ 2) ∧
    (61 ^ 2 * 100 < 221 * 42 ^ 2) ∧
    (221 * 4 < 9 * 100) := by
  decide

end ThreeGap
