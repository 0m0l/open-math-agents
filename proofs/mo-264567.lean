import OMAStatements.S_mo_264567
import Mathlib
-- Credit: @pankajarm
-- Proof: output-length lower bound. sigma_1 and sigma_{n-1} are conjugate, any conjugator word
-- has length at least n - 2 (image in the symmetric group), while a polynomial-time TM2 machine
-- can only output polylogarithmically many symbols on the O(log n)-length input.

namespace OMA.X183W3

open Turing

instance finTM2KFintype (tm : FinTM2) : Fintype tm.K := tm.kFin

instance finTM2ΛFintype (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | TM2.Stmt.push _ _ q => pushCount q + 1
  | TM2.Stmt.peek _ _ q => pushCount q
  | TM2.Stmt.pop _ _ q => pushCount q
  | TM2.Stmt.load _ q => pushCount q
  | TM2.Stmt.branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | TM2.Stmt.goto _ => 0
  | TM2.Stmt.halt => 0

def stkSize {K : Type} [Fintype K] {Γ : K → Type} (S : ∀ k, List (Γ k)) : ℕ :=
  ∑ k, (S k).length

lemma stkSize_update {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    stkSize (Function.update S k l) + (S k).length = stkSize S + l.length := by
  unfold stkSize
  have h1 := Finset.sum_erase_add (Finset.univ : Finset K) (fun j => (Function.update S k l j).length)
    (Finset.mem_univ k)
  have h2 := Finset.sum_erase_add (Finset.univ : Finset K) (fun j => (S j).length)
    (Finset.mem_univ k)
  have h3 : ∑ j ∈ Finset.univ.erase k, (Function.update S k l j).length =
      ∑ j ∈ Finset.univ.erase k, (S j).length := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  omega

lemma stepAux_size {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)),
    stkSize (TM2.stepAux q v S).stk ≤ stkSize S + pushCount q := by
  induction q with
  | push k f q ih =>
    intro v S
    have := stkSize_update S k (f v :: S k)
    have h := ih v (Function.update S k (f v :: S k))
    simp only [List.length_cons] at this
    simp only [TM2.stepAux, pushCount] at h ⊢
    omega
  | peek k f q ih =>
    intro v S
    simpa [TM2.stepAux, pushCount] using ih _ S
  | pop k f q ih =>
    intro v S
    have := stkSize_update S k (S k).tail
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 : (S k).tail.length ≤ (S k).length := by simp
    simp only [TM2.stepAux, pushCount] at h ⊢
    omega
  | load a q ih =>
    intro v S
    simpa [TM2.stepAux, pushCount] using ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [TM2.stepAux, pushCount]
    cases f v
    · have := ih₂ v S; simp only [cond_false]; omega
    · have := ih₁ v S; simp only [cond_true]; omega
  | goto f =>
    intro v S; simp [TM2.stepAux, pushCount]
  | halt =>
    intro v S; simp [TM2.stepAux, pushCount]

def maxPush (tm : FinTM2) : ℕ :=
  ∑ l : tm.Λ, pushCount (tm.m l)

lemma step_size (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') :
    stkSize c'.stk ≤ stkSize c.stk + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    cases h
    have h1 := stepAux_size (tm.m l) v S
    have h2 : pushCount (tm.m l) ≤ maxPush tm := by
      unfold maxPush
      exact Finset.single_le_sum (f := fun l => pushCount (tm.m l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    change _ ≤ stkSize S + _
    exact le_trans h1 (by omega)

lemma iter_size (tm : FinTM2) (t : ℕ) : ∀ (c : tm.Cfg) (c' : tm.Cfg),
    (flip bind tm.step)^[t] (some c) = some c' →
    stkSize c'.stk ≤ stkSize c.stk + t * maxPush tm := by
  induction t with
  | zero => intro c c' h; simp at h; subst h; simp
  | succ t ih =>
    intro c c' h
    rw [Function.iterate_succ_apply'] at h
    cases hm : (flip bind tm.step)^[t] (some c) with
    | none => rw [hm] at h; exact absurd h (by intro h'; cases h')
    | some c'' =>
      rw [hm] at h
      have h1 := ih c c'' hm
      have h2 := step_size tm c'' c' h
      rw [Nat.succ_mul]; omega

lemma initList_size (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    stkSize (initList tm s).stk = s.length := by
  unfold stkSize
  rw [Finset.sum_eq_single tm.k₀]
  · simp [initList]
  · intro b _ hb; simp [initList, hb]
  · intro h; exact absurd (Finset.mem_univ tm.k₀) h

lemma haltList_size (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    s.length ≤ stkSize (haltList tm s).stk := by
  unfold stkSize
  have := Finset.single_le_sum (f := fun k => ((haltList tm s).stk k).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ tm.k₁)
  simpa [haltList] using this

lemma output_length_bound (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (o : List (tm.Γ tm.k₁))
    (m : ℕ) (h : TM2OutputsInTime tm s (some o) m) : o.length ≤ s.length + m * maxPush tm := by
  obtain ⟨⟨t, ht⟩, hle⟩ := h
  have := iter_size tm t _ _ ht
  rw [initList_size] at this
  have h2 := haltList_size tm o
  have h3 : t * maxPush tm ≤ m * maxPush tm := Nat.mul_le_mul_right _ hle
  omega


open OMA.S_mo_264567

def swapGen (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

lemma swapGen_rels (n : ℕ) : ∀ r ∈ braidRels n, FreeGroup.lift (swapGen n) r = 1 := by
  rintro r ⟨i, j, (⟨hij, rfl⟩ | ⟨hij, rfl⟩)⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]
    have hj : swapGen n j = Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩ := by
      simp only [swapGen, hij]
    rw [hj]
    unfold swapGen
    set a : Fin n := ⟨i.val, by omega⟩
    set b : Fin n := ⟨i.val + 1, by omega⟩
    set c : Fin n := ⟨i.val + 2, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
    have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
    rw [Equiv.swap_mul_swap_mul_swap hab hac, Equiv.swap_comm a b, Equiv.swap_comm b c,
      Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm, Equiv.swap_comm]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]
    unfold swapGen
    have hd : Equiv.Perm.Disjoint (Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩)
        (Equiv.swap (⟨j.val, by omega⟩ : Fin n) ⟨j.val + 1, by omega⟩) := by
      apply Equiv.Perm.disjoint_swap_swap
      simp [Fin.ext_iff]; omega
    exact hd.commute.eq

lemma lift_word_disp (n : ℕ) (z : Word n) : ∀ a : Fin n,
    ((FreeGroup.lift (swapGen n) (wordToFree z)) a).val ≤ a.val + z.length := by
  induction z with
  | nil => intro a; simp [wordToFree]
  | cons l z ih =>
    intro a
    obtain ⟨i, s⟩ := l
    have hinv : (swapGen n i)⁻¹ = swapGen n i := Equiv.swap_inv _ _
    have key : ∀ b : Fin n, ((swapGen n i) b).val ≤ b.val + 1 := by
      intro b
      simp only [swapGen, Equiv.swap_apply_def]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have h1 := ih a
    cases s
    · simp only [wordToFree, map_mul, map_inv, FreeGroup.lift_apply_of, hinv,
        Equiv.Perm.mul_apply, List.length_cons, Bool.false_eq_true, if_false]
      have := key ((FreeGroup.lift (swapGen n)) (wordToFree z) a)
      omega
    · simp only [wordToFree, map_mul, FreeGroup.lift_apply_of,
        Equiv.Perm.mul_apply, List.length_cons, if_true]
      have := key ((FreeGroup.lift (swapGen n)) (wordToFree z) a)
      omega

lemma growth (A d : ℕ) : ∃ j : ℕ, A * (j + 1) ^ d < 2 ^ j := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)).comp
    (Filter.tendsto_add_atTop_nat 1)
  have hpos : (0 : ℝ) < 1 / (2 * (A + 1)) := by positivity
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  refine ⟨j, ?_⟩
  simp only [Function.comp, Nat.cast_add, Nat.cast_one] at hj
  have h2 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  rw [div_lt_div_iff₀ h2 (by positivity)] at hj
  have : ((A * (j + 1) ^ d : ℕ) : ℝ) < ((2 ^ j : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ] at hj
    nlinarith [pow_nonneg (by positivity : (0:ℝ) ≤ j + 1) d, pow_pos (by norm_num : (0:ℝ) < 2) j]
  exact_mod_cast this

lemma poly_bound (p : Polynomial ℕ) (x : ℕ) :
    p.eval x ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (x + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  have : i ≤ p.natDegree := by simp at hi; omega
  calc x ^ i ≤ (x + 1) ^ i := Nat.pow_le_pow_left (by omega) _
    _ ≤ (x + 1) ^ p.natDegree := Nat.pow_le_pow_right (by omega) this

lemma encNat_length (k : ℕ) : (encNat k).length = 2 * k.size + 2 := by
  have : ∀ l : List Bool, (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]; simp; omega
  simp only [encNat, List.length_append, this, Nat.size_eq_bits_len]; simp

lemma flatMap_length_ge {α β : Type} (l : List α) (g : α → List β) (hg : ∀ a, 1 ≤ (g a).length) :
    l.length ≤ (l.flatMap g).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hg a; omega

lemma encWord_length_ge {n : ℕ} (z : Word n) : z.length ≤ (encWord z).length := by
  unfold encWord
  have := flatMap_length_ge z (fun l => encNat l.1.val ++ [l.2]) (by intro a; simp)
  simp only [List.length_append]; omega


lemma conj_step (n : ℕ) (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    IsConj (PresentedGroup.of i : BraidGroup n) (PresentedGroup.of j) := by
  have hmem : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ braidRels n :=
    ⟨i, j, Or.inl ⟨hij, rfl⟩⟩
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv] at h1
  rw [mul_inv_eq_one] at h1
  rw [isConj_iff]
  refine ⟨PresentedGroup.of i * PresentedGroup.of j, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  have h2 : (PresentedGroup.mk (braidRels n) (FreeGroup.of i)) = PresentedGroup.of i := rfl
  have h3 : (PresentedGroup.mk (braidRels n) (FreeGroup.of j)) = PresentedGroup.of j := rfl
  rw [h2, h3] at h1
  simp only [mul_assoc] at h1 ⊢
  exact h1

lemma conj_chain (N : ℕ) : ∀ k (hk : k ≤ N),
    IsConj (PresentedGroup.of (⟨0, by omega⟩ : Fin (N + 2 - 1)) : BraidGroup (N + 2))
      (PresentedGroup.of (⟨k, by omega⟩ : Fin (N + 2 - 1))) := by
  intro k
  induction k with
  | zero => intro _; exact IsConj.refl _
  | succ k ih =>
    intro hk
    exact (ih (by omega)).trans (conj_step (N + 2) _ _ rfl)

lemma evalWord_single (n : ℕ) (i : Fin (n - 1)) :
    evalWord ([(i, true)] : Word n) = PresentedGroup.of i := by
  simp [evalWord, wordToFree]
  rfl

lemma perm_lower (N : ℕ) (z : Word (N + 2))
    (h : evalWord ([(⟨N, by omega⟩, true)] : Word (N + 2)) =
      evalWord z * evalWord ([(⟨0, by omega⟩, true)] : Word (N + 2)) * (evalWord z)⁻¹) :
    N ≤ z.length := by
  have h' := congrArg (PresentedGroup.toGroup (swapGen_rels (N + 2))) h
  simp only [map_mul, map_inv, evalWord_single, PresentedGroup.toGroup.of] at h'
  have hz : PresentedGroup.toGroup (swapGen_rels (N + 2)) (evalWord z) =
      FreeGroup.lift (swapGen (N + 2)) (wordToFree z) := rfl
  rw [hz] at h'
  set P := FreeGroup.lift (swapGen (N + 2)) (wordToFree z)
  have hd := lift_word_disp (N + 2) z ⟨0, by omega⟩
  change (P ⟨0, by omega⟩).val ≤ 0 + z.length at hd
  unfold swapGen at h'
  rw [← Equiv.swap_apply_apply] at h'
  by_contra hlt
  push Not at hlt
  have e1 := congrArg (fun g : Equiv.Perm (Fin (N + 2)) => g (P ⟨0, by omega⟩)) h'
  simp only at e1
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] at e1
  · have := P.injective e1
    simp at this
  · intro he; have := congrArg Fin.val he; simp only at this; omega
  · intro he; have := congrArg Fin.val he; simp only at this; omega


lemma fin_zero_lt (j : ℕ) : 0 < 2 ^ j + 2 - 1 := by simp

lemma fin_top_lt (j : ℕ) : 2 ^ j < 2 ^ j + 2 - 1 := by simp

lemma input_length (j : ℕ) :
    (encInstance ([((⟨0, fin_zero_lt j⟩ : Fin (2 ^ j + 2 - 1)), true)] : Word (2 ^ j + 2))
      ([((⟨2 ^ j, fin_top_lt j⟩ : Fin (2 ^ j + 2 - 1)), true)] : Word (2 ^ j + 2))).length
      ≤ 32 * (j + 1) := by
  have hs1 : (2 ^ j + 2).size ≤ j + 2 := by
    rw [Nat.size_le]
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h4 : 2 ^ (j + 2) = 2 ^ j * 4 := by rw [pow_add]; norm_num
    rw [h4]; omega
  have hs2 : (2 ^ j).size ≤ j + 2 := le_trans (Nat.size_le_size (by omega)) hs1
  simp only [encInstance, encWord, List.length_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, encNat_length, List.length_cons, List.length_nil]
  simp only [Nat.size_zero, Nat.zero_add, Nat.size_one]
  omega

theorem conjSearchHard : type_of% @OMA.S_mo_264567.main := by
  rintro ⟨f, ⟨tmc⟩, hf⟩
  obtain ⟨j, hj⟩ := growth (32 + maxPush tmc.tm *
    (∑ i ∈ Finset.range (tmc.time.natDegree + 1), tmc.time.coeff i) * 33 ^ tmc.time.natDegree)
    (tmc.time.natDegree + 1)
  have hconj : IsConj (evalWord ([((⟨0, fin_zero_lt j⟩ : Fin (2 ^ j + 2 - 1)), true)] : Word (2 ^ j + 2)))
      (evalWord ([((⟨2 ^ j, fin_top_lt j⟩ : Fin (2 ^ j + 2 - 1)), true)] : Word (2 ^ j + 2))) := by
    rw [evalWord_single, evalWord_single]
    exact conj_chain (2 ^ j) (2 ^ j) le_rfl
  obtain ⟨z, hfz, hzy⟩ := hf (2 ^ j + 2) _ _ hconj
  have hP := perm_lower (2 ^ j) z hzy
  have hout := output_length_bound tmc.tm _ _ _ (tmc.outputsFun (encInstance
    ([((⟨0, fin_zero_lt j⟩ : Fin (2 ^ j + 2 - 1)), true)] : Word (2 ^ j + 2)) ([((⟨2 ^ j, fin_top_lt j⟩ : Fin (2 ^ j + 2 - 1)), true)] : Word (2 ^ j + 2))))
  simp only [List.length_map, id] at hout
  rw [hfz] at hout
  have hz := encWord_length_ge z
  have hL := input_length j
  set L := (encInstance ([((⟨0, fin_zero_lt j⟩ : Fin (2 ^ j + 2 - 1)), true)] : Word (2 ^ j + 2))
    ([((⟨2 ^ j, fin_top_lt j⟩ : Fin (2 ^ j + 2 - 1)), true)] : Word (2 ^ j + 2))).length
  set p := tmc.time
  set C := maxPush tmc.tm
  set S := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  set D := p.natDegree
  have hev := poly_bound p L
  have h33 : (L + 1) ^ D ≤ 33 ^ D * (j + 1) ^ D := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have hj1 : (j + 1) ^ D ≤ (j + 1) ^ (D + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hj2 : j + 1 ≤ (j + 1) ^ (D + 1) := by
    calc j + 1 = (j + 1) ^ 1 := (pow_one _).symm
      _ ≤ (j + 1) ^ (D + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have e1 : p.eval L * C ≤ C * S * 33 ^ D * (j + 1) ^ (D + 1) := by
    calc p.eval L * C ≤ S * (L + 1) ^ D * C := Nat.mul_le_mul_right _ hev
      _ ≤ S * (33 ^ D * (j + 1) ^ D) * C := by gcongr
      _ ≤ S * (33 ^ D * (j + 1) ^ (D + 1)) * C := by gcongr
      _ = C * S * 33 ^ D * (j + 1) ^ (D + 1) := by ring
  have e2 : (32 + C * S * 33 ^ D) * (j + 1) ^ (D + 1) =
      32 * (j + 1) ^ (D + 1) + C * S * 33 ^ D * (j + 1) ^ (D + 1) := by ring
  omega

end OMA.X183W3

theorem OMA.solution : type_of% @OMA.S_mo_264567.main := OMA.X183W3.conjSearchHard
