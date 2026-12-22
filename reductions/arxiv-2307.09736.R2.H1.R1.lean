import OMAReductions.R_arxiv_2307_09736_R2
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/arxiv-2307.09736.R2.H1

namespace OMA.R_arxiv_2307_09736_R2_H1_R1

open Finset Matrix

def H1 : Prop :=
  ∀ n : ℕ, 259 ≤ n → n % 4 = 1 →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ n ≤ p^k+1 ∧
      (p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3))) →
    (∃ S : Submonoid ℕ, 2 ∈ S ∧
      (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 →
        (p^k % 4 = 3 → p^k + 1 ∈ S) ∧
        (p^k % 4 = 1 → 2 * (p^k + 1) ∈ S)) ∧
      92 ∈ S ∧ 116 ∈ S ∧ 156 ∈ S ∧ 172 ∈ S ∧ 188 ∈ S ∧ 236 ∈ S ∧
      (∀ m : ℕ, n ≤ m → m ≤ n + 3 → m ∉ S)) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 259 ≤ n → n % 4 = 3 →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ n ≤ p^k+1 ∧
      (p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3))) →
    (∃ S : Submonoid ℕ, 2 ∈ S ∧
      (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 →
        (p^k % 4 = 3 → p^k + 1 ∈ S) ∧
        (p^k % 4 = 1 → 2 * (p^k + 1) ∈ S)) ∧
      92 ∈ S ∧ 116 ∈ S ∧ 156 ∈ S ∧ 172 ∈ S ∧ 188 ∈ S ∧ 236 ∈ S ∧
      (∀ m : ℕ, n ≤ m → m ≤ n + 3 → m ∉ S)) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

section Helpers

open OMA.R_arxiv_2307_09736_R2

private def PM (x : ℤ) : Prop := x = 1 ∨ x = -1

private def SymHad (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
    (∀ i j, PM (H i j)) ∧ ∀ i j, i ≠ j → ∑ z, H i z * H j z = 0

private theorem pack {α : Type} [Fintype α] {n : ℕ} (hc : Fintype.card α = n)
    (H : Matrix α α ℤ) (hs : H.IsSymm) (hp : ∀ i j, PM (H i j))
    (ho : ∀ i j, i ≠ j → ∑ z, H i z * H j z = 0) : SymHad n := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨Matrix.of fun i j => H (e i) (e j), Matrix.IsSymm.ext fun _ _ => hs.apply _ _,
    fun _ _ => hp _ _, fun i j h => ?_⟩
  exact (e.sum_comp (fun z => H (e i) z * H (e j) z)).trans (ho _ _ (e.injective.ne h))

private theorem syl (k : ℕ) : SymHad (2^k) := by
  refine pack (α := Fin k → Bool) (by simp [Fintype.card_fun])
    (Matrix.of fun x y => ∏ t, if (x t && y t) = true then (-1 : ℤ) else 1)
    (Matrix.IsSymm.ext fun i j => syl_symm j i) syl_pm syl_orth

private theorem symMul {m k : ℕ} (hm : SymHad m) (hk : SymHad k) : SymHad (m*k) := by
  obtain ⟨A,sa,pa,oa⟩ := hm
  obtain ⟨B,sb,pb,ob⟩ := hk
  refine pack (α := Fin m × Fin k) (by simp)
    (Matrix.of fun i j => A i.1 j.1 * B i.2 j.2) ?_ ?_ ?_
  · exact Matrix.IsSymm.ext fun i j => congrArg₂ (· * ·) (sa.apply _ _) (sb.apply _ _)
  · intro i j
    rcases pa i.1 j.1 with h|h <;> rcases pb i.2 j.2 with g|g <;> simp [PM,h,g]
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    rw [Fintype.sum_prod_type]
    have rearr (x : Fin m) (y : Fin k) := mul_mul_mul_comm (A i x) (B u y) (A j x) (B v y)
    simp only [Matrix.of_apply, rearr,
      ← Finset.mul_sum, ← Finset.sum_mul]
    by_cases e : i = j
    · have f : u ≠ v := fun g => h (Prod.ext e g)
      rw [ob u v f, mul_zero]
    · rw [oa i j e, zero_mul]

private def symHadSubmonoid : Submonoid ℕ where
  carrier := {m | SymHad m}
  one_mem' := syl 0
  mul_mem' := fun h g => symMul h g

set_option maxHeartbeats 1200000 in
private theorem doubleConf {α : Type} [Fintype α] [DecidableEq α]
    (C : Matrix α α ℤ) (hs : C.IsSymm) (hz : ∀ i, C i i = 0)
    (hp : ∀ i j, i ≠ j → PM (C i j))
    (ho : ∀ i j, i ≠ j → ∑ z, C i z * C j z = 0) :
    SymHad (2 * Fintype.card α) := by
  let E : Matrix α α ℤ := fun i j => if i = j then 1 else 0
  let H : Matrix (Bool × α) (Bool × α) ℤ := fun i j =>
    if i.1 = j.1 then (if i.1 then -(C i.2 j.2 + E i.2 j.2) else C i.2 j.2 + E i.2 j.2)
    else C i.2 j.2 - E i.2 j.2
  refine pack (by simp) H ?_ ?_ ?_
  · apply Matrix.IsSymm.ext
    rintro ⟨u,i⟩ ⟨v,j⟩
    have e : C j i = C i j := hs.apply _ _
    by_cases hij : i = j
    · subst j
      cases u <;> cases v <;> simp [H, E]
    · have hji : j ≠ i := Ne.symm hij
      cases u <;> cases v <;> simp [H, E, e, hij, hji]
  · rintro ⟨u,i⟩ ⟨v,j⟩
    by_cases h : i = j
    · subst j
      cases u <;> cases v <;> norm_num [PM,H,E,hz]
    · rcases hp i j h with e|e <;> cases u <;> cases v <;> norm_num [PM,H,E,e,h]
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    have same (hne : i ≠ j) : ∑ z, 2 * (C i z * C j z) = 0 := by
      rw [← Finset.mul_sum, ho i j hne, mul_zero]
    have cross : ∑ z, (2 * (if i = z then C j z else 0) -
        2 * (if j = z then C i z else 0)) = 0 := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, show C j i = C i j from hs.apply _ _]
    cases u <;> cases v
    · have ne : i ≠ j := fun e => h (Prod.ext rfl e)
      refine Eq.trans ?_ (same ne)
      apply sum_congr rfl
      intro z _
      simp [H,E]
      split_ifs <;> first | ring1 | grind
    · refine Eq.trans ?_ cross
      apply sum_congr rfl
      intro z _
      simp [H,E]
      split_ifs <;> ring
    · apply neg_eq_zero.mp
      rw [← Finset.sum_neg_distrib]
      refine Eq.trans ?_ cross
      apply sum_congr rfl
      intro z _
      simp [H,E]
      split_ifs <;> ring
    · have ne : i ≠ j := fun e => h (Prod.ext rfl e)
      refine Eq.trans ?_ (same ne)
      apply sum_congr rfl
      intro z _
      simp [H,E]
      split_ifs <;> first | ring1 | grind

private theorem typeII {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hf : ringChar F ≠ 2) (h4 : Fintype.card F % 4 = 1) :
    SymHad (2 * Fintype.card (Option F)) := by
  have hn : quadraticChar F (-1) = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0)) with h|h
    · exact h
    · exact False.elim ((quadraticChar_neg_one_iff_not_isSquare.mp h)
        (by simp [FiniteField.isSquare_neg_one_iff, h4]))
  let C : Matrix (Option F) (Option F) ℤ := fun i j => match i,j with
    | none, none => 0
    | some a, some b => quadraticChar F (a-b)
    | _, _ => 1
  have row (a : F) : ∑ z, quadraticChar F (a-z) = 0 := by
    exact ((Equiv.subLeft a).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hf)
  apply doubleConf C
  · apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> simp only [C] <;> try rfl
    rename_i a b
    rw [show b-a = (-1:F)*(a-b) by ring, map_mul, hn, one_mul]
  · intro i
    cases i <;> simp [C]
  · intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rename_i a b
      have hab : a ≠ b := fun e => h (congrArg some e)
      exact quadraticChar_dichotomy (sub_ne_zero.mpr hab)
  · intro i j h
    rw [Fintype.sum_option]
    cases i <;> cases j <;> try contradiction
    · simp only [C, zero_mul, one_mul, zero_add, row]
    · simp only [C, mul_zero, mul_one, zero_add, row]
    · rename_i a b
      have hab : a ≠ b := fun e => h (congrArg some e)
      have corr : ∑ z, quadraticChar F (a-z) * quadraticChar F (b-z) = -1 := by
        refine Eq.trans ?_ (char_corr hf a b hab)
        apply Fintype.sum_equiv (Equiv.neg F)
        intro z
        simp [sub_eq_add_neg]
      simp only [C, mul_one, one_mul]
      rw [corr]
      norm_num

private theorem paley (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≠ 0) :
    (p^k % 4 = 3 → SymHad (p^k+1)) ∧
    (p^k % 4 = 1 → SymHad (2*(p^k+1))) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hh : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    exact hp2
  have hc : Fintype.card F = p^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk
  constructor
  · intro h
    obtain ⟨A,s,e,o⟩ := paley_border_exact hh (by rwa [hc])
    exact pack (by simp [hc]) A s e o
  · intro h
    simpa only [Fintype.card_option,hc] using typeII hh (by rwa [hc])

section ArrayProof

variable {G : Type} [AddCommGroup G] [Fintype G]

private def circ (a : G → ℤ) (i z : G) := a (i-z)
private def rev (b : G → ℤ) (i z : G) := b (i+z)
private def flipSeq (b : G → ℤ) (x : G) := b (-x)
private def innerRow (f g : G → G → ℤ) (i j : G) := ∑ z, f i z * g j z

private theorem swapCirc (a b : G → ℤ) (i j : G) :
    innerRow (circ a) (rev b) i j = innerRow (rev b) (circ a) i j := by
  unfold innerRow
  apply Fintype.sum_equiv (Equiv.addLeft (j-i))
  intro z
  change a (i-z) * b (j+z) = b (i+(j-i+z)) * a (j-(j-i+z))
  rw [show i+(j-i+z) = j+z by abel, show j-(j-i+z) = i-z by abel, mul_comm]

private theorem swapRev (b d : G → ℤ) (i j : G) :
    innerRow (rev b) (rev (flipSeq d)) i j =
      innerRow (rev d) (rev (flipSeq b)) i j := by
  unfold innerRow
  apply Fintype.sum_equiv (Equiv.subLeft (-i-j))
  intro z
  change b (i+z) * d (-(j+z)) = d (i+(-i-j-z)) * b (-(j+(-i-j-z)))
  rw [show i+(-i-j-z) = -(j+z) by abel, show -(j+(-i-j-z)) = i+z by abel, mul_comm]

private theorem flipBoth (b d : G → ℤ) (i j : G) :
    innerRow (rev (flipSeq b)) (rev (flipSeq d)) i j =
      innerRow (rev d) (rev b) i j := by
  unfold innerRow
  apply Fintype.sum_equiv (Equiv.subLeft (-i-j))
  intro z
  change b (-(i+z)) * d (-(j+z)) = d (i+(-i-j-z)) * b (j+(-i-j-z))
  rw [show i+(-i-j-z) = -(j+z) by abel, show j+(-i-j-z) = -(i+z) by abel, mul_comm]

private theorem swapBack (b d : G → ℤ) (i j : G) :
    innerRow (rev (flipSeq b)) (rev d) i j =
      innerRow (rev (flipSeq d)) (rev b) i j := by
  unfold innerRow
  apply Fintype.sum_equiv (Equiv.subLeft (-i-j))
  intro z
  change b (-(i+z)) * d (j+z) = d (-(i+(-i-j-z))) * b (j+(-i-j-z))
  rw [show -(i+(-i-j-z)) = j+z by abel, show j+(-i-j-z) = -(i+z) by abel, mul_comm]

private def blocks (a b d : G → ℤ) (i z : G) : Matrix (Fin 4) (Fin 4) ℤ :=
  let A := circ a i z
  let U := rev b i z
  let V := rev d i z
  let W := rev (flipSeq b) i z
  let X := rev (flipSeq d) i z
  !![A, U, U, V; U, -X, -A, W; U, -A, X, -W; V, W, -W, -A]

set_option maxHeartbeats 3000000 in
private theorem propus_symHad (a b d : G → ℤ)
    (pm : ∀ x, PM (a x) ∧ PM (b x) ∧ PM (d x))
    (ev : ∀ x, a (-x) = a x)
    (cor : ∀ s : G, s ≠ 0 →
      ∑ x, (a x * a (x+s) + 2 * b x * b (x+s) + d x * d (x+s)) = 0) :
    SymHad (4 * Fintype.card G) := by
  let H : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := fun i z => blocks a b d i.2 z.2 i.1 z.1
  refine pack (by simp) H ?_ ?_ ?_
  · apply Matrix.IsSymm.ext
    rintro ⟨r,i⟩ ⟨t,j⟩
    have e : a (j-i) = a (i-j) := by rw [← neg_sub i j, ev]
    fin_cases r <;> fin_cases t <;> simp [H,blocks,circ,rev,flipSeq,e,add_comm j i] <;>
      try (congr 1; abel)
  · rintro ⟨r,i⟩ ⟨t,j⟩
    have pa (x) := (pm x).1
    have pb (x) := (pm x).2.1
    have pd (x) := (pm x).2.2
    have pn {x : ℤ} (h : PM x) : PM (-x) := by
      rcases h with h|h <;> norm_num [PM,h]
    fin_cases r <;> fin_cases t <;> simp [H,blocks,circ,rev,flipSeq] <;>
      first | exact pa _ | exact pb _ | exact pd _ | exact pn (pa _) | exact pn (pb _) | exact pn (pd _)
  · rintro ⟨r,i⟩ ⟨t,j⟩ h
    have diag (ne : i ≠ j) :
        innerRow (circ a) (circ a) i j + 2 * innerRow (rev b) (rev b) i j +
          innerRow (rev d) (rev d) i j = 0 := by
      have aa : innerRow (circ a) (circ a) i j = innerRow (rev a) (rev a) i j := by
        unfold innerRow
        apply Fintype.sum_equiv (Equiv.neg G)
        intro z
        simp [circ,rev,sub_eq_add_neg]
      rw [aa]
      unfold innerRow
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Eq.trans ?_ (cor (j-i) (sub_ne_zero.mpr ne.symm))
      apply Fintype.sum_equiv (Equiv.addLeft i)
      intro z
      change a (i+z)*a (j+z) + 2*(b (i+z)*b (j+z)) + d (i+z)*d (j+z) =
        a (i+z)*a (i+z+(j-i)) + 2*b (i+z)*b (i+z+(j-i)) + d (i+z)*d (i+z+(j-i))
      rw [show i+z+(j-i) = j+z by abel]
      ring
    have ca := swapCirc a b i j
    have cb := swapCirc a d i j
    have cc := swapCirc a (flipSeq b) i j
    have cd := swapCirc a (flipSeq d) i j
    have be := swapRev b d i j
    have bf := swapBack b d i j
    have bb := flipBoth b b i j
    have dd := flipBoth d d i j
    have bd := flipBoth b d i j
    have db := flipBoth d b i j
    unfold innerRow at ca cb cc cd be bf bb dd bd db diag
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases r <;> fin_cases t <;>
      simp [H,blocks,neg_mul,mul_neg,Finset.sum_neg_distrib] <;>
      first
      | linarith only [ca,cb,cc,cd,be,bf,bb,dd,bd,db]
      | have ne : i ≠ j := fun e => h (Prod.ext rfl e)
        linarith only [diag ne,bb,dd]

end ArrayProof

-- Evaluate only cyclic correlations. The two folds avoid computing Finset unions.
private def checkAll : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, f => f 0 && checkAll n (fun i => f i.succ)

private def total : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun i => f i.succ)

private theorem allOk (n : ℕ) (f : Fin n → Bool) (h : checkAll n f = true) :
    ∀ i, f i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [checkAll, Bool.and_eq_true] at h
    intro i
    exact Fin.cases (motive := fun j => f j = true) h.1 (ih _ h.2) i

private theorem totalOk (n : ℕ) (f : Fin n → ℤ) : total n f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Fin.sum_univ_succ, ih]

private def signAt {m : ℕ} (l : List ℤ) (x : ZMod (m+1)) : ℤ :=
  l.getD x.val 0

private def checkSeed (m : ℕ) (a b d : ZMod (m+1) → ℤ) : Bool :=
  checkAll (m+1) fun (s : Fin (m+1)) =>
    let x : ZMod (m+1) := s
    decide ((a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
      (d x = 1 ∨ d x = -1) ∧ a (-x) = a x) &&
    decide (x ≠ 0 → total (m+1) (fun y =>
      let z : ZMod (m+1) := y
      a z * a (z+x) + 2*b z*b (z+x) + d z*d (z+x)) = 0)

private theorem seedOk (m : ℕ) (a b d : ZMod (m+1) → ℤ)
    (h : checkSeed m a b d = true) : SymHad (4*(m+1)) := by
  unfold checkSeed at h
  have ok := allOk (m+1) _ h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [← ZMod.card (m+1)]
  apply propus_symHad a b d
  · intro x
    have e := (ok x).1
    exact ⟨e.1,e.2.1,e.2.2.1⟩
  · exact fun x => (ok x).1.2.2.2
  · intro s hs
    have e := (ok s).2 hs
    rw [totalOk] at e
    refine Eq.trans ?_ e
    apply Fintype.sum_equiv (show ZMod (m+1) ≃ Fin (m+1) from Equiv.refl _)
    intro x
    rfl

set_option maxHeartbeats 4000000 in
private theorem seed92 : SymHad 92 :=
  seedOk 22
    (signAt (m := 22) [1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1])
    (signAt (m := 22) [1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1])
    (signAt (m := 22) [1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1])
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem seed116 : SymHad 116 :=
  seedOk 28
    (signAt (m := 28) [-1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1])
    (signAt (m := 28) [1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1])
    (signAt (m := 28) [1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1])
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem seed156 : SymHad 156 :=
  seedOk 38
    (signAt (m := 38) [1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1])
    (signAt (m := 38) [-1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1])
    (signAt (m := 38) [1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1])
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem seed172 : SymHad 172 :=
  seedOk 42
    (signAt (m := 42) [-1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1])
    (signAt (m := 42) [1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1])
    (signAt (m := 42) [1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1])
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem seed188 : SymHad 188 :=
  seedOk 46
    (signAt (m := 46) [1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1])
    (signAt (m := 46) [-1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1])
    (signAt (m := 46) [-1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1])
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem seed236 : SymHad 236 :=
  seedOk 58
    (signAt (m := 58) [-1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1])
    (signAt (m := 58) [1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1])
    (signAt (m := 58) [1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1])
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem smallTable (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 64) :
    SymHad (4*k) := by
  have h2 : SymHad 2 := syl 1
  have h4 : SymHad 4 := symMul h2 h2
  have h8 : SymHad 8 := symMul h2 h4
  have h12 : SymHad 12 := (paley 11 1 (by decide) (by decide) (by decide)).1 (by decide)
  have h16 : SymHad 16 := symMul h2 h8
  have h20 : SymHad 20 := (paley 19 1 (by decide) (by decide) (by decide)).1 (by decide)
  have h24 : SymHad 24 := symMul h2 h12
  have h28 : SymHad 28 := (paley 13 1 (by decide) (by decide) (by decide)).2 (by decide)
  have h32 : SymHad 32 := symMul h2 h16
  have h36 : SymHad 36 := (paley 17 1 (by decide) (by decide) (by decide)).2 (by decide)
  have h40 : SymHad 40 := symMul h2 h20
  have h44 : SymHad 44 := (paley 43 1 (by decide) (by decide) (by decide)).1 (by decide)
  have h48 : SymHad 48 := symMul h2 h24
  have h52 : SymHad 52 := (paley 5 2 (by decide) (by decide) (by decide)).2 (by decide)
  have h56 : SymHad 56 := symMul h2 h28
  have h60 : SymHad 60 := (paley 59 1 (by decide) (by decide) (by decide)).1 (by decide)
  have h64 : SymHad 64 := symMul h2 h32
  have h68 : SymHad 68 := (paley 67 1 (by decide) (by decide) (by decide)).1 (by decide)
  have h72 : SymHad 72 := symMul h2 h36
  have h76 : SymHad 76 := (paley 37 1 (by decide) (by decide) (by decide)).2 (by decide)
  have h80 : SymHad 80 := symMul h2 h40
  have h84 : SymHad 84 := (paley 83 1 (by decide) (by decide) (by decide)).1 (by decide)
  have h88 : SymHad 88 := symMul h2 h44
  have h92 : SymHad 92 := seed92
  have h96 : SymHad 96 := symMul h2 h48
  have h100 : SymHad 100 := (paley 7 2 (by decide) (by decide) (by decide)).2 (by decide)
  have h104 : SymHad 104 := symMul h2 h52
  have h108 : SymHad 108 := (paley 107 1 (by decide) (by decide) (by decide)).1 (by decide)
  have h112 : SymHad 112 := symMul h2 h56
  have h116 : SymHad 116 := seed116
  have h120 : SymHad 120 := symMul h2 h60
  have h124 : SymHad 124 := (paley 61 1 (by decide) (by decide) (by decide)).2 (by decide)
  have h128 : SymHad 128 := symMul h2 h64
  have h132 : SymHad 132 := (paley 131 1 (by decide) (by decide) (by decide)).1 (by decide)
  have h136 : SymHad 136 := symMul h2 h68
  have h140 : SymHad 140 := (paley 139 1 (by decide) (by decide) (by decide)).1 (by decide)
  have h144 : SymHad 144 := symMul h2 h72
  have h148 : SymHad 148 := (paley 73 1 (by decide) (by decide) (by decide)).2 (by decide)
  have h152 : SymHad 152 := symMul h2 h76
  have h156 : SymHad 156 := seed156
  have h160 : SymHad 160 := symMul h2 h80
  have h164 : SymHad 164 := (paley 163 1 (by decide +kernel) (by decide) (by decide)).1 (by decide)
  have h168 : SymHad 168 := symMul h2 h84
  have h172 : SymHad 172 := seed172
  have h176 : SymHad 176 := symMul h2 h88
  have h180 : SymHad 180 := (paley 179 1 (by decide +kernel) (by decide) (by decide)).1 (by decide)
  have h184 : SymHad 184 := symMul h2 h92
  have h188 : SymHad 188 := seed188
  have h192 : SymHad 192 := symMul h2 h96
  have h196 : SymHad 196 := (paley 97 1 (by decide) (by decide) (by decide)).2 (by decide)
  have h200 : SymHad 200 := symMul h2 h100
  have h204 : SymHad 204 := (paley 101 1 (by decide) (by decide) (by decide)).2 (by decide)
  have h208 : SymHad 208 := symMul h2 h104
  have h212 : SymHad 212 := (paley 211 1 (by decide +kernel) (by decide) (by decide)).1 (by decide)
  have h216 : SymHad 216 := symMul h2 h108
  have h220 : SymHad 220 := (paley 109 1 (by decide) (by decide) (by decide)).2 (by decide)
  have h224 : SymHad 224 := symMul h2 h112
  have h228 : SymHad 228 := (paley 227 1 (by decide +kernel) (by decide) (by decide)).1 (by decide)
  have h232 : SymHad 232 := symMul h2 h116
  have h236 : SymHad 236 := seed236
  have h240 : SymHad 240 := symMul h2 h120
  have h244 : SymHad 244 := (paley 11 2 (by decide) (by decide) (by decide)).2 (by decide)
  have h248 : SymHad 248 := symMul h2 h124
  have h252 : SymHad 252 := (paley 251 1 (by decide +kernel) (by decide) (by decide)).1 (by decide)
  have h256 : SymHad 256 := symMul h2 h128
  interval_cases k
  · exact h4
  · exact h8
  · exact h12
  · exact h16
  · exact h20
  · exact h24
  · exact h28
  · exact h32
  · exact h36
  · exact h40
  · exact h44
  · exact h48
  · exact h52
  · exact h56
  · exact h60
  · exact h64
  · exact h68
  · exact h72
  · exact h76
  · exact h80
  · exact h84
  · exact h88
  · exact h92
  · exact h96
  · exact h100
  · exact h104
  · exact h108
  · exact h112
  · exact h116
  · exact h120
  · exact h124
  · exact h128
  · exact h132
  · exact h136
  · exact h140
  · exact h144
  · exact h148
  · exact h152
  · exact h156
  · exact h160
  · exact h164
  · exact h168
  · exact h172
  · exact h176
  · exact h180
  · exact h184
  · exact h188
  · exact h192
  · exact h196
  · exact h200
  · exact h204
  · exact h208
  · exact h212
  · exact h216
  · exact h220
  · exact h224
  · exact h228
  · exact h232
  · exact h236
  · exact h240
  · exact h244
  · exact h248
  · exact h252
  · exact h256

private def Good (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

private theorem truncateHad {n m : ℕ} (h : m ∈ symHadSubmonoid)
    (lo : n ≤ m) (hi : m ≤ n+3) : Good n := by
  change SymHad m at h
  obtain ⟨A,s,p,o⟩ := h
  obtain ⟨H,u,v,w⟩ := restrict_bound n (by simpa using lo) 0 A s p
    (fun i j ne => by simp [o i j ne])
  refine ⟨H,u,v,fun i j ne => (w i j ne).trans ?_⟩
  rw [Fintype.card_fin]
  omega

set_option maxRecDepth 20000 in
private theorem small_odd_lt_259 (n : ℕ) (hn : 0 < n) (ho : Odd n) (lt : n < 259) :
    Good n := by
  by_cases e : n = 257
  · subst n
    exact near_odd_primepow 257 257 1 (by decide +kernel) (by decide) (by decide)
      (by decide) (Or.inl (by decide))
  obtain ⟨k,hk⟩ := ho
  exact truncateHad (m := 4*((n+3)/4)) (smallTable _ (by omega) (by omega))
    (by omega) (by omega)

end Helpers

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R2.H1 := by
  intro h1 h2 n hn ho _ hp
  by_cases lt : n < 259
  · exact small_odd_lt_259 n hn ho lt
  by_cases near : ∃ m ∈ symHadSubmonoid, n ≤ m ∧ m ≤ n+3
  · obtain ⟨m,h,l,u⟩ := near
    exact truncateHad h l u
  have gap (m : ℕ) (l : n ≤ m) (u : m ≤ n+3) : m ∉ symHadSubmonoid :=
    fun h => near ⟨m,h,l,u⟩
  obtain ⟨k,hk⟩ := ho
  have res : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases res with e|e
  · exact h1 n (by omega) e hp ⟨symHadSubmonoid,syl 1,paley,seed92,seed116,
      seed156,seed172,seed188,seed236,gap⟩
  · exact h2 n (by omega) e hp ⟨symHadSubmonoid,syl 1,paley,seed92,seed116,
      seed156,seed172,seed188,seed236,gap⟩

end OMA.R_arxiv_2307_09736_R2_H1_R1
