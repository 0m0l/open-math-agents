import OMAStatements.S_mo_215012
import Mathlib

namespace OMA.P215012
open OMA.S_mo_215012 Finset
open scoped Classical

theorem avg_const (p c : ℝ) : avg p (fun _ => c) = c := by simp only [avg]; ring

theorem indep_of_const {I : Type*} [Fintype I] (p : ℝ) (X : I → Bool → ℝ) (i0 : I)
    (hX : ∀ i, i ≠ i0 → ∀ b, X i b = X i false) : independent p X := by
  intro E
  have key : ∀ b, (if ∀ i, X i b ∈ E i then (1:ℝ) else 0) =
      (if X i0 b ∈ E i0 then (1:ℝ) else 0) *
        ∏ i ∈ univ.erase i0, (if X i false ∈ E i then (1:ℝ) else 0) := by
    intro b
    have h1 : (if ∀ i, X i b ∈ E i then (1:ℝ) else 0) =
        ∏ i, (if X i b ∈ E i then (1:ℝ) else 0) := by
      rw [Finset.prod_boole]; simp
    rw [h1, ← Finset.mul_prod_erase univ _ (mem_univ i0)]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [hX i (ne_of_mem_erase hi) b]
  have hL : avg p (fun b => if ∀ i, X i b ∈ E i then (1:ℝ) else 0) =
      avg p (fun b => if X i0 b ∈ E i0 then (1:ℝ) else 0) *
        ∏ i ∈ univ.erase i0, (if X i false ∈ E i then (1:ℝ) else 0) := by
    simp only [avg, key]; ring
  rw [hL, ← Finset.mul_prod_erase univ _ (mem_univ i0)]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have : (fun b => if X i b ∈ E i then (1:ℝ) else 0) = fun _ => if X i false ∈ E i then 1 else 0 := by
    funext b; rw [hX i (ne_of_mem_erase hi) b]
  rw [this, avg_const]

theorem sum_weights (p : ℝ) (r : ℕ) :
    ∑ bits : Fin r → Bool, ∏ t, bern p (bits t) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin r) (b : Bool) => bern p b)]
  simp [bern]

theorem family_valid (K : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (j : Fin K) :
    valid p (family p j) {none, some j} := by
  have hc : ({none, some j} : Finset (Option (Fin K)))ᶜ = univ.filter (fun i => i ≠ none ∧ i ≠ some j) := by
    ext i; simp
  have hzero : ∀ i ∈ ({none, some j} : Finset (Option (Fin K)))ᶜ, ∀ b, family p j i b = 0 := by
    intro i hi b
    rw [hc, mem_filter] at hi
    obtain ⟨_, h1, h2⟩ := hi
    rcases i with _ | i
    · exact absurd rfl h1
    · simp only [family]
      rw [if_neg]
      rintro ⟨rfl, _⟩
      exact h2 rfl
  have hne : (none : Option (Fin K)) ≠ some j := by simp
  have avgN : avg p (family p j none) = 100 / p := by simp only [avg, family]; ring
  have avgS : avg p (family p j (some j)) = 2 := by
    simp only [avg, family]; simp; field_simp
  have varN : variance p (family p j none) = 0 := by
    simp only [variance, avg, family]; ring
  have varS : variance p (family p j (some j)) = 4 * (1 - p) / p := by
    simp only [variance, avg, family]; simp; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i b
    rcases i with _ | i
    · simp only [family]; positivity
    · simp only [family]; split_ifs <;> first | positivity | rfl | norm_num
  · rw [sum_pair hne, avgN, avgS]
    have : 100 ≤ 100 / p := by rw [le_div_iff₀ hp]; nlinarith
    linarith
  · rw [Finset.sum_eq_zero]; · norm_num
    intro i hi
    simp only [avg, hzero i hi]; ring
  · simp only [sum_pair hne]
    rw [avgN, avgS, varN, varS]
    have h1 : 100 / p ≥ 100 := by rw [ge_iff_le, le_div_iff₀ hp]; nlinarith
    have e1 : (100/p)^2/100 = 100/p^2 := by field_simp
    have e2 : 4*(1-p)/p ≤ 100/p^2 := by
      rw [div_le_div_iff₀ hp (by positivity)]; nlinarith
    have e3 : (100/p)^2 ≤ (100/p+2)^2 := by nlinarith [h1]
    have e4 := div_le_div_of_nonneg_right e3 (by norm_num : (0:ℝ) ≤ 100)
    linarith
  · rw [Finset.sum_eq_zero]; · norm_num
    intro i hi
    simp only [variance, avg, hzero i hi]; ring

theorem bound2 (K r : ℕ) (p : ℝ) (hK : 0 < K) (hp : 0 < p) (hp1 : p ≤ 1) (d : Rule r K)
    (hd : validRule d) :
    ∃ j : Fin K, independent p (family p j) ∧ valid p (family p j) {none, some j} ∧
      success d p (family p j) ≤ (r:ℝ) * p + 4 / (K:ℝ) := by
  obtain ⟨hd0, hd1, hd4⟩ := hd
  let x0 : Fin r → Option (Fin K) → ℝ := fun _ i => match i with
    | none => 100 / p
    | some _ => 0
  let g : Fin K → ℝ := fun j => ∑ T, if some j ∈ T then d x0 T else 0
  have hg0 : ∀ j, 0 ≤ g j := fun j => sum_nonneg (fun T _ => by split_ifs; exact hd0 _ _; rfl)
  have hsumg : ∑ j, g j ≤ ∑ _j : Fin K, (4 / (K:ℝ)) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hK.ne')]
    simp only [g]
    rw [Finset.sum_comm]
    calc ∑ T, ∑ j : Fin K, (if some j ∈ T then d x0 T else 0)
        ≤ ∑ T, 4 * d x0 T := by
          apply sum_le_sum
          intro T _
          rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
          by_cases hT : T.card ≤ 4
          · apply mul_le_mul_of_nonneg_right _ (hd0 _ _)
            have : (univ.filter (fun j : Fin K => some j ∈ T)).card ≤ T.card := by
              apply Finset.card_le_card_of_injOn (fun j => some j)
              · intro j hj; simpa using hj
              · intro a _ b _ h; simpa using h
            exact_mod_cast this.trans hT
          · rw [hd4 x0 T (by omega)]; simp
      _ = 4 := by rw [← mul_sum, hd1 x0, mul_one]
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le univ_nonempty hsumg
  refine ⟨j, indep_of_const p (family p j) (some j) ?_, family_valid K p hp hp1 j, ?_⟩
  · intro i hi b
    rcases i with _ | i
    · rfl
    · simp only [family]
      rw [if_neg, if_neg]
      · rintro ⟨h, _⟩; exact hi (by rw [h])
      · rintro ⟨h, _⟩; exact hi (by rw [h])
  -- success bound
  let bits0 : Fin r → Bool := fun _ => false
  let w : (Fin r → Bool) → ℝ := fun bits => ∏ t, bern p (bits t)
  have hw0 : ∀ bits, 0 ≤ w bits := fun bits => prod_nonneg (fun t _ => by
    simp only [bern]; split_ifs <;> linarith)
  let h : (Fin r → Bool) → ℝ := fun bits => ∑ T, if residual p (family p j) T < 2 then
      d (fun t i => family p j i (bits t)) T else 0
  have hh1 : ∀ bits, h bits ≤ 1 := by
    intro bits
    calc h bits ≤ ∑ T, d (fun t i => family p j i (bits t)) T := by
          apply sum_le_sum; intro T _; split_ifs; · exact le_rfl
          · exact hd0 _ _
      _ = 1 := hd1 _
  have hobs0 : (fun t i => family p j i (bits0 t)) = x0 := by
    funext t i
    rcases i with _ | i
    · rfl
    · simp [family, bits0, x0]
  have hres : ∀ T, ¬ some j ∈ T → ¬ residual p (family p j) T < 2 := by
    intro T hT
    have hmem : some j ∈ Tᶜ := by simpa using hT
    have hnn : ∀ i ∈ Tᶜ, 0 ≤ avg p (family p j i) := by
      intro i _
      simp only [avg]
      rcases i with _ | i
      · simp only [family]; nlinarith [div_pos (by norm_num : (0:ℝ) < 100) hp]
      · simp only [family]
        have : 0 ≤ (if i = j ∧ true = true then 2 / p else 0 : ℝ) := by split_ifs <;> positivity
        have : 0 ≤ (if i = j ∧ false = true then 2 / p else 0 : ℝ) := by split_ifs <;> positivity
        nlinarith
    have := single_le_sum hnn hmem
    have hS : avg p (family p j (some j)) = 2 := by
      simp only [avg, family]; simp; field_simp
    unfold OMA.S_mo_215012.residual
    rw [hS] at this
    linarith
  have hh0 : h bits0 ≤ g j := by
    simp only [h, g, hobs0]
    apply sum_le_sum
    intro T _
    by_cases hT : some j ∈ T
    · rw [if_pos hT]; split_ifs; · exact le_rfl
      · exact hd0 _ _
    · rw [if_neg hT, if_neg (hres T hT)]
  have hwb0 : w bits0 = (1 - p) ^ r := by
    simp [w, bits0, bern]
  have hsucc : success d p (family p j) = ∑ bits, w bits * h bits := rfl
  rw [hsucc]
  calc ∑ bits, w bits * h bits ≤ ∑ bits, w bits * (if bits = bits0 then g j else 1) := by
        apply sum_le_sum
        intro bits _
        apply mul_le_mul_of_nonneg_left _ (hw0 bits)
        split_ifs with hb
        · rw [hb]; exact hh0
        · exact hh1 bits
    _ = ∑ bits, w bits + w bits0 * (g j - 1) := by
        have : ∀ bits, w bits * (if bits = bits0 then g j else 1) =
            w bits + (if bits = bits0 then w bits * (g j - 1) else 0) := by
          intro bits; split_ifs <;> ring
        rw [sum_congr rfl (fun bits _ => this bits), sum_add_distrib, sum_ite_eq']
        simp
    _ ≤ (r:ℝ) * p + 4 / (K:ℝ) := by
        rw [sum_weights p r, hwb0]
        have hb : 1 - (r:ℝ) * p ≤ (1 - p) ^ r := by
          have := one_add_mul_le_pow (a := -p) (by linarith) r
          simpa [sub_eq_add_neg] using this
        have hpow : (1 - p) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hpow0 : 0 ≤ (1 - p) ^ r := pow_nonneg (by linarith) r
        have := hg0 j
        nlinarith

end OMA.P215012

open OMA.S_mo_215012 OMA.P215012 Finset in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_215012.main := by
  refine ⟨?_, fun K r p hK hp hp1 d hd => bound2 K r p hK hp hp1 d hd, ?_⟩
  · intro p hp hp1
    refine ⟨?_, ?_, ?_⟩
    · apply indep_of_const p (fixedFive p) 1
      intro i hi b
      simp [fixedFive, hi]
    · have h01 : (0 : Fin 5) ≠ 1 := by decide
      have hc : ({0, 1} : Finset (Fin 5))ᶜ = {2, 3, 4} := by decide
      have a0 : avg p (fixedFive p 0) = 100 / p := by simp [avg, fixedFive]; ring
      have a1 : avg p (fixedFive p 1) = 2 := by simp [avg, fixedFive]; field_simp
      have v0 : variance p (fixedFive p 0) = 0 := by simp [variance, avg, fixedFive]; ring
      have v1 : variance p (fixedFive p 1) = 4 * (1 - p) / p := by
        simp [variance, avg, fixedFive]; field_simp; ring
      have aq : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → avg p (fixedFive p i) = 1 / 4 := by
        intro i h0 h1; simp [avg, fixedFive, h0, h1]; ring
      have vq : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → variance p (fixedFive p i) = 0 := by
        intro i h0 h1; simp [variance, avg, fixedFive, h0, h1]; ring
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i b
        simp only [fixedFive]
        split_ifs <;> first | positivity | norm_num
      · rw [sum_pair h01, a0, a1]
        have : 100 ≤ 100 / p := by rw [le_div_iff₀ hp]; nlinarith
        linarith
      · rw [hc]
        rw [sum_insert (by decide), sum_insert (by decide), sum_singleton,
          aq 2 (by decide) (by decide), aq 3 (by decide) (by decide), aq 4 (by decide) (by decide)]
        norm_num
      · rw [sum_pair h01, sum_pair h01, a0, a1, v0, v1]
        have h1 : 100 / p ≥ 100 := by rw [ge_iff_le, le_div_iff₀ hp]; nlinarith
        have e1 : (100/p)^2/100 = 100/p^2 := by field_simp
        have e2 : 4*(1-p)/p ≤ 100/p^2 := by
          rw [div_le_div_iff₀ hp (by positivity)]; nlinarith
        have e3 : (100/p)^2 ≤ (100/p+2)^2 := by nlinarith [h1]
        have e4 := div_le_div_of_nonneg_right e3 (by norm_num : (0:ℝ) ≤ 100)
        linarith
      · rw [hc]
        rw [sum_insert (by decide), sum_insert (by decide), sum_singleton,
          vq 2 (by decide) (by decide), vq 3 (by decide) (by decide), vq 4 (by decide) (by decide)]
        norm_num
    · intro select hsel
      have hsingle : ∀ b, ∃ j, (select b)ᶜ = {j} := fun b =>
        Finset.card_eq_one.mp (by rw [Finset.card_compl, (hsel b).1]; simp)
      have hmemj : ∀ b j, (select b)ᶜ = {j} → ∀ i, i ∈ select b ↔ i ≠ j := by
        intro b j hj i
        have := Finset.mem_compl (s := select b) (a := i)
        rw [hj, Finset.mem_singleton] at this
        tauto
      have hresj : ∀ b j, (select b)ᶜ = {j} →
          OMA.S_mo_215012.residual p (fixedFive p) (select b) = avg p (fixedFive p j) := by
        intro b j hj
        unfold OMA.S_mo_215012.residual
        rw [hj, sum_singleton]
      have hF : ¬ OMA.S_mo_215012.residual p (fixedFive p) (select false) < 2 := by
        obtain ⟨j, hj⟩ := hsingle false
        rw [hresj false j hj]
        have hj1 : j = 1 := by
          by_contra hne
          have h1 : (1 : Fin 5) ∈ select false := (hmemj false j hj 1).mpr (Ne.symm hne)
          have hjn : j ∉ select false := by rw [hmemj false j hj]; simp
          have := (hsel false).2 1 h1 j hjn
          fin_cases j <;> simp [fixedFive] at this hne <;> linarith [div_pos (by norm_num : (0:ℝ) < 100) hp]
        rw [hj1]
        simp [avg, fixedFive]
        field_simp
        norm_num
      have hT : OMA.S_mo_215012.residual p (fixedFive p) (select true) < 2 := by
        obtain ⟨j, hj⟩ := hsingle true
        rw [hresj true j hj]
        have hjn : j ∉ select true := by rw [hmemj true j hj]; simp
        have hj0 : j ≠ 0 := by
          intro h0
          have h2 : (2 : Fin 5) ∈ select true := (hmemj true j hj 2).mpr (by rw [h0]; decide)
          have := (hsel true).2 2 h2 j hjn
          rw [h0] at this
          simp [fixedFive] at this
          have : (100:ℝ) ≤ 100 / p := by rw [le_div_iff₀ hp]; nlinarith
          linarith
        have hj1 : j ≠ 1 := by
          intro h1
          have h2 : (2 : Fin 5) ∈ select true := (hmemj true j hj 2).mpr (by rw [h1]; decide)
          have := (hsel true).2 2 h2 j hjn
          rw [h1] at this
          simp [fixedFive] at this
          have : (2:ℝ) ≤ 2 / p := by rw [le_div_iff₀ hp]; nlinarith
          linarith
        simp [avg, fixedFive, hj0, hj1]
        linarith
      rw [Fintype.sum_bool, if_pos hT, if_neg hF]
      simp [bern]
  · intro r ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
    have hKpos : 0 < K := by
      have : (0:ℝ) < K := lt_trans (by positivity) hK
      exact_mod_cast this
    let p : ℝ := min 1 (ε / (2 * ((r:ℝ) + 1)))
    have hp : 0 < p := lt_min one_pos (by positivity)
    have hp1 : p ≤ 1 := min_le_left _ _
    refine ⟨K, p, hKpos, hp, hp1, fun d hd => ?_⟩
    obtain ⟨j, h1, h2, h3⟩ := bound2 K r p hKpos hp hp1 d hd
    refine ⟨j, h1, h2, lt_of_le_of_lt h3 ?_⟩
    have e1 : (r:ℝ) * p ≤ (r:ℝ) * (ε / (2 * ((r:ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg r)
    have e2 : (r:ℝ) * (ε / (2 * ((r:ℝ) + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e3 : 4 / (K:ℝ) < ε / 2 := by
      have hKr : (0:ℝ) < K := by exact_mod_cast hKpos
      rw [div_lt_div_iff₀ hKr (by norm_num)]
      rw [div_lt_iff₀ hε] at hK
      nlinarith
    linarith
