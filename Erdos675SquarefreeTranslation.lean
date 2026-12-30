module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos675

/-- `IsTranslation A n t` says that $t \geq 1$ and, for all $1 \leq a \leq n$, $a \in A$ if and
only if $a + t \in A$. -/
def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (a ∈ A ↔ a + t ∈ A)

/-- A set $A \subseteq \mathbb{N}$ has the translation property if, for every $n$, there is an
integer $t_n \geq 1$ such that, for all $1 \leq a \leq n$, $a \in A$ if and only if
$a + t_n \in A$. -/
def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

end Erdos675

namespace Erdos675SquarefreeTranslation

open Erdos675

private lemma sum_inv_sq_le_inv (M d : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc (M + 1) (M + d), (1 : ℚ) / (m : ℚ) ^ 2 ≤
      1 / (M : ℚ) - 1 / ((M + d : ℕ) : ℚ) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hsplit : Finset.Icc (M + 1) (M + (d + 1)) =
        insert (M + (d + 1)) (Finset.Icc (M + 1) (M + d)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M + (d + 1) ∉ Finset.Icc (M + 1) (M + d) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot]
    have hterm : (1 : ℚ) / ((M + (d + 1) : ℕ) : ℚ) ^ 2 ≤
        1 / ((M + d : ℕ) : ℚ) - 1 / ((M + (d + 1) : ℕ) : ℚ) := by
      have ha : (0 : ℚ) < ((M + d : ℕ) : ℚ) := by positivity
      have hb : (0 : ℚ) < ((M + (d + 1) : ℕ) : ℚ) := by positivity
      have hdiff : ((M + (d + 1) : ℕ) : ℚ) = ((M + d : ℕ) : ℚ) + 1 := by
        push_cast; ring
      rw [div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hb)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma card_bad_le {K a P q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q P) :
    ((Finset.Icc 1 K).filter (fun k => q ∣ a + k * P)).card ≤ K / q + 1 := by
  let B := (Finset.Icc 1 K).filter (fun k => q ∣ a + k * P)
  have hmaps : ∀ k ∈ B, k / q ∈ Finset.range (K / q + 1) := by
    intro k hk
    have hkK : k ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hkK)
  have hinj : Set.InjOn (fun k => k / q) (B : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hdiv
    have hd₁ : q ∣ a + k₁ * P := (Finset.mem_filter.mp hk₁).2
    have hd₂ : q ∣ a + k₂ * P := (Finset.mem_filter.mp hk₂).2
    have haux : ∀ x y : ℕ, q ∣ a + x * P → q ∣ a + y * P → x / q = y / q → x ≤ y → x = y := by
      intro x y hx hy hxy hle
      have hsub : q ∣ (a + y * P) - (a + x * P) := Nat.dvd_sub hy hx
      have heq : (a + y * P) - (a + x * P) = (y - x) * P := by
        have h1 : x * P ≤ y * P := Nat.mul_le_mul_right P hle
        rw [Nat.add_sub_add_left, ← Nat.sub_mul]
      rw [heq] at hsub
      have hdvd_diff : q ∣ y - x := hcop.dvd_of_dvd_mul_right hsub
      have hlt : y - x < q := by
        have h1 := Nat.div_add_mod x q
        have h2 := Nat.div_add_mod y q
        have hm1 : x % q < q := Nat.mod_lt x hq
        have hm2 : y % q < q := Nat.mod_lt y hq
        have hqeq : q * (x / q) = q * (y / q) := congrArg (q * ·) hxy
        omega
      rcases hdvd_diff with ⟨c, hc⟩
      have hc0 : c = 0 := by
        by_contra hne
        have : 1 ≤ c := by omega
        have : q ≤ q * c := Nat.le_mul_of_pos_right q (by omega)
        omega
      rw [hc0, mul_zero] at hc
      omega
    rcases le_total k₁ k₂ with hle | hle
    · exact haux k₁ k₂ hd₁ hd₂ hdiv hle
    · exact (haux k₂ k₁ hd₂ hd₁ hdiv.symm hle).symm
  calc
    B.card ≤ (Finset.range (K / q + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = K / q + 1 := Finset.card_range _

private lemma coprime_finset_prod {a : ℕ} {T : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ q ∈ T, Nat.Coprime a (f q)) : Nat.Coprime a (∏ q ∈ T, f q) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert b s hbs ih =>
    rw [Finset.prod_insert hbs]
    exact (h b (Finset.mem_insert_self b s)).mul_right
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

theorem squarefree_proof : HasTranslationProperty {m : ℕ | Squarefree m} := by
  intro n
  by_cases hn0 : n = 0
  · refine ⟨1, le_rfl, fun a ha1 han => ?_⟩
    omega
  have hn1 : 1 ≤ n := by omega
  let M : ℕ := 2 * n
  have hM1 : 1 ≤ M := by omega
  let PrimesM : Finset ℕ := (Finset.range (M + 1)).filter Nat.Prime
  let P : ℕ := ∏ p ∈ PrimesM, p ^ 2
  have hP_pos : 1 ≤ P := by
    have : 0 < P := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos 2
    omega
  let L : ℕ := 4 * n * P + 4 * n + 1
  let K : ℕ := L ^ 2 * P
  let R : ℕ := L * P + n
  have hMR : M ≤ R := by
    have h1 : 4 * n ≤ L := by omega
    have h2 : L ≤ L * P := Nat.le_mul_of_pos_right L hP_pos
    omega
  let badP : Finset ℕ := (Finset.Icc (M + 1) R).filter Nat.Prime
  let bad : ℕ → ℕ → Finset ℕ := fun a p =>
    (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * P)
  let allBad : Finset ℕ :=
    ((Finset.Icc 1 n) ×ˢ badP).biUnion (fun ap => bad ap.1 ap.2)
  have hallBad_sub : allBad ⊆ Finset.Icc 1 K := by
    intro k hk
    obtain ⟨ap, _, hkb⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp hkb).1
  -- Bound the cardinality of allBad in ℚ.
  have hcop_P : ∀ p ∈ badP, Nat.Coprime (p ^ 2) P := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_gt : M < p := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      omega
    refine Nat.Coprime.pow_left 2 ?_
    refine coprime_finset_prod fun q hq => ?_
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_le : q ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    have hpq : p ≠ q := by omega
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow_right 2
  have hcard_allBad_nat :
      allBad.card ≤ ∑ _a ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (M + 1) R, (K / m ^ 2 + 1) := by
    calc
      allBad.card ≤ ∑ ap ∈ (Finset.Icc 1 n) ×ˢ badP, (bad ap.1 ap.2).card :=
        Finset.card_biUnion_le
      _ = ∑ a ∈ Finset.Icc 1 n, ∑ p ∈ badP, (bad a p).card := Finset.sum_product _ _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 n, ∑ p ∈ badP, (K / p ^ 2 + 1) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun p hp => ?_
        have hp_pos : 0 < p ^ 2 := pow_pos (Finset.mem_filter.mp hp).2.pos 2
        exact card_bad_le hp_pos (hcop_P p hp)
      _ ≤ ∑ _a ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (M + 1) R, (K / m ^ 2 + 1) := by
        refine Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcard_allBad_lt : allBad.card < K := by
    have hq_le : (allBad.card : ℚ) ≤
        (n : ℚ) * ((K : ℚ) * (∑ m ∈ Finset.Icc (M + 1) R, (1 : ℚ) / (m : ℚ) ^ 2) + (R : ℚ)) := by
      have h1 : (allBad.card : ℚ) ≤
          ∑ _a ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (M + 1) R, (((K / m ^ 2 + 1 : ℕ) : ℚ)) := by
        exact_mod_cast hcard_allBad_nat
      have hinner : ∑ m ∈ Finset.Icc (M + 1) R, (((K / m ^ 2 + 1 : ℕ) : ℚ)) ≤
          (K : ℚ) * (∑ m ∈ Finset.Icc (M + 1) R, (1 : ℚ) / (m : ℚ) ^ 2) + (R : ℚ) := by
        have hterm : ∀ m ∈ Finset.Icc (M + 1) R,
            (((K / m ^ 2 + 1 : ℕ) : ℚ)) ≤ (K : ℚ) * ((1 : ℚ) / (m : ℚ) ^ 2) + 1 := by
          intro m hm
          have hm_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by
            have hm1 : 1 ≤ m := by
              have := (Finset.mem_Icc.mp hm).1
              omega
            positivity
          push_cast
          have hdiv : ((K / m ^ 2 : ℕ) : ℚ) ≤ (K : ℚ) / (m : ℚ) ^ 2 := by
            rw [le_div_iff₀ hm_pos]
            exact_mod_cast Nat.div_mul_le_self K (m ^ 2)
          linarith [show (K : ℚ) * ((1 : ℚ) / (m : ℚ) ^ 2) = (K : ℚ) / (m : ℚ) ^ 2 by ring]
        calc
          ∑ m ∈ Finset.Icc (M + 1) R, (((K / m ^ 2 + 1 : ℕ) : ℚ))
              ≤ ∑ m ∈ Finset.Icc (M + 1) R, ((K : ℚ) * ((1 : ℚ) / (m : ℚ) ^ 2) + 1) :=
            Finset.sum_le_sum hterm
          _ = (K : ℚ) * (∑ m ∈ Finset.Icc (M + 1) R, (1 : ℚ) / (m : ℚ) ^ 2) +
                ((Finset.Icc (M + 1) R).card : ℚ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (K : ℚ) * (∑ m ∈ Finset.Icc (M + 1) R, (1 : ℚ) / (m : ℚ) ^ 2) + (R : ℚ) := by
            have hcc : (Finset.Icc (M + 1) R).card ≤ R := by
              rw [Nat.card_Icc]
              omega
            gcongr
      calc
        (allBad.card : ℚ) ≤
            ∑ _a ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (M + 1) R, (((K / m ^ 2 + 1 : ℕ) : ℚ)) := h1
        _ = (n : ℚ) * ∑ m ∈ Finset.Icc (M + 1) R, (((K / m ^ 2 + 1 : ℕ) : ℚ)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : n + 1 - 1 = n := by omega
          rw [this]
        _ ≤ (n : ℚ) * ((K : ℚ) * (∑ m ∈ Finset.Icc (M + 1) R, (1 : ℚ) / (m : ℚ) ^ 2) + (R : ℚ)) := by
          gcongr
    have htele : ∑ m ∈ Finset.Icc (M + 1) R, (1 : ℚ) / (m : ℚ) ^ 2 ≤ 1 / (M : ℚ) := by
      have hsum := sum_inv_sq_le_inv M (R - M) hM1
      have hMR_eq : M + (R - M) = R := by omega
      rw [hMR_eq] at hsum
      have hR_pos : (0 : ℚ) < (R : ℚ) := by positivity
      have hinv_pos : (0 : ℚ) < 1 / (R : ℚ) := by positivity
      linarith
    have hq_lt : (allBad.card : ℚ) < (K : ℚ) := by
      have hK_nonneg : (0 : ℚ) ≤ (K : ℚ) := by positivity
      have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
      have h2 : (n : ℚ) * ((K : ℚ) * (1 / (M : ℚ)) + (R : ℚ)) = (K : ℚ) / 2 + (n : ℚ) * (R : ℚ) := by
        have hMq : (M : ℚ) = 2 * (n : ℚ) := by dsimp only [M]; push_cast; ring
        rw [hMq]
        field_simp
      have h3 : (allBad.card : ℚ) ≤ (K : ℚ) / 2 + (n : ℚ) * (R : ℚ) := by
        calc
          (allBad.card : ℚ)
              ≤ (n : ℚ) * ((K : ℚ) * (∑ m ∈ Finset.Icc (M + 1) R, (1 : ℚ) / (m : ℚ) ^ 2) + (R : ℚ)) := hq_le
          _ ≤ (n : ℚ) * ((K : ℚ) * (1 / (M : ℚ)) + (R : ℚ)) := by gcongr
          _ = (K : ℚ) / 2 + (n : ℚ) * (R : ℚ) := h2
      have h4 : 2 * (n * R) < K := by
        have hR_eq : R = L * P + n := rfl
        have hKP : K = L * L * P := by dsimp only [K]; ring
        have hL_ge : 4 * n * P + 4 * n + 1 = L := rfl
        have h1 : 2 * n * (L * P) ≤ L * (4 * n * P) * P := by
          have ha : 2 * n ≤ 4 * n * P := by nlinarith
          calc
            2 * n * (L * P) ≤ (4 * n * P) * (L * P) := Nat.mul_le_mul_right (L * P) ha
            _ = L * (4 * n * P) * P := by ring
        have h2 : 2 * n * n < L * (4 * n + 1) * P := by
          have hnL : n ≤ L := by omega
          have h2a : 2 * n * n < n * (4 * n + 1) := by nlinarith
          have h2b : n * (4 * n + 1) ≤ L * (4 * n + 1) := Nat.mul_le_mul_right (4 * n + 1) hnL
          have h2c : L * (4 * n + 1) ≤ L * (4 * n + 1) * P :=
            Nat.le_mul_of_pos_right (L * (4 * n + 1)) hP_pos
          omega
        have hK_split : L * (4 * n * P) * P + L * (4 * n + 1) * P = K := by
          rw [hKP, ← hL_ge]; ring
        have hR2 : 2 * (n * R) = 2 * n * (L * P) + 2 * n * n := by
          rw [hR_eq]; ring
        omega
      have h4q : 2 * ((n : ℚ) * (R : ℚ)) < (K : ℚ) := by exact_mod_cast h4
      linarith
    exact_mod_cast hq_lt
  have hIcc_card : (Finset.Icc 1 K).card = K := by
    rw [Nat.card_Icc]
    omega
  have hex_good : ∃ k ∈ Finset.Icc 1 K, k ∉ allBad := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.Icc 1 K ⊆ allBad := fun k hk => hnone k hk
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨k, hkIcc, hkNotBad⟩ := hex_good
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
  have hkK : k ≤ K := (Finset.mem_Icc.mp hkIcc).2
  refine ⟨k * P, Nat.mul_le_mul hk1 hP_pos, fun a ha1 han => ?_⟩
  change Squarefree a ↔ Squarefree (a + k * P)
  rw [Nat.squarefree_iff_prime_squarefree, Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro hsq p hp hp2
    have hp2' : p ^ 2 ∣ a + k * P := by simpa [sq] using hp2
    by_cases hpM : p ≤ M
    · have hp_mem : p ∈ PrimesM := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
      have hpP : p ^ 2 ∣ P := Finset.dvd_prod_of_mem (fun q => q ^ 2) hp_mem
      have hpkP : p ^ 2 ∣ k * P := dvd_mul_of_dvd_right hpP k
      have hpa : p ^ 2 ∣ a := (Nat.dvd_add_left hpkP).mp hp2'
      exact hsq p hp (by simpa [sq] using hpa)
    · have hp_gt : M + 1 ≤ p := by omega
      have hbound : p ^ 2 ≤ R ^ 2 := by
        have h1 : p ^ 2 ≤ a + k * P := Nat.le_of_dvd (by omega) hp2'
        have h2 : a + k * P ≤ n + K * P := by
          have : k * P ≤ K * P := Nat.mul_le_mul_right P hkK
          omega
        have h3 : n + K * P ≤ R ^ 2 := by
          have hR_sq : R ^ 2 = L ^ 2 * P ^ 2 + 2 * L * P * n + n ^ 2 := by
            dsimp only [R]; ring
          have hKP_eq : K * P = L ^ 2 * P ^ 2 := by
            dsimp only [K]; ring
          have hn_le : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
          omega
        omega
      have hpR : p ≤ R := by nlinarith
      have hp_badP : p ∈ badP := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_gt, hpR⟩, hp⟩
      have hk_bad : k ∈ allBad := by
        refine Finset.mem_biUnion.mpr ⟨(a, p), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, han⟩, hp_badP⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨hkIcc, hp2'⟩
      exact hkNotBad hk_bad
  · intro hsq p hp hp2
    have hp2' : p ^ 2 ∣ a := by simpa [sq] using hp2
    have hp_le_a : p ≤ a := Nat.le_of_dvd (by omega) (dvd_trans (dvd_mul_left p p) hp2)
    have hp_mem : p ∈ PrimesM := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have hpP : p ^ 2 ∣ P := Finset.dvd_prod_of_mem (fun q => q ^ 2) hp_mem
    have hpkP : p ^ 2 ∣ k * P := dvd_mul_of_dvd_right hpP k
    have hsum : p ^ 2 ∣ a + k * P := dvd_add hp2' hpkP
    exact hsq p hp (by simpa [sq] using hsum)

end Erdos675SquarefreeTranslation
