import OMAStatements.S_oeis_a157656
import Mathlib
section
namespace OMA.R_oeis_a157656_R1
section
open OMA.S_oeis_a157656
lemma cycle_bound {ι : Type} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (n p : ℕ) (rooms : 1 + ∑ i, d i ≤ n)
    (period : ∀ t : ℕ, (∀ i, d i ∣ t) → p ∣ t) : p ≤ a n := by
  classical
  let V := Option ((i : ι) × Fin (d i))
  have space : Fintype.card V ≤ n := by simpa [V, Nat.add_comm] using rooms
  let e : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb space)
  let s := e none
  let v (i : ι) (t : ℕ) := e (some ⟨i, ⟨t % d i, Nat.mod_lt _ (hd i)⟩⟩)
  have distinct (i : ι) (t : ℕ) : s ≠ v i t := by
    intro h
    have hh := e.injective h
    cases hh
  have decode (i j : ι) (t u : ℕ) (h : v i t = v j u) :
      i = j ∧ t % d i = u % d j := by
    have h' := Option.some.inj (e.injective h)
    exact ⟨congrArg Sigma.fst h', congrArg (fun x : (i : ι) × Fin (d i) => x.2.val) h'⟩
  have same (i : ι) {k t : ℕ} (h : k ≡ t [MOD d i]) : v i k = v i t := by
    unfold v
    congr 3
    exact Fin.ext h
  let E : Fin n → Fin n → Prop := fun x y =>
    (x = s ∧ ∃ i, y = v i 0) ∨
    ∃ i t, x = v i t ∧ y = v i (t+1)
  have orbit (k : ℕ) : reach E s (k+1) = Set.range (fun i => v i k) := by
    induction k with
    | zero =>
      ext y
      change (∃ x ∈ ({s} : Set (Fin n)), E x y) ↔ _
      simp only [Set.mem_singleton_iff, exists_eq_left]
      constructor
      · rintro (⟨_,i,rfl⟩ | ⟨i,t,hs,_⟩)
        · exact ⟨i,rfl⟩
        · exact (distinct i t hs).elim
      · rintro ⟨i,rfl⟩
        exact Or.inl ⟨rfl,i,rfl⟩
    | succ k ih =>
      ext y
      change (∃ x ∈ reach E s (k+1), E x y) ↔ _
      rw [ih]
      constructor
      · rintro ⟨x,⟨i,rfl⟩,h⟩
        rcases h with ⟨h,_⟩ | ⟨j,t,h,rfl⟩
        · exact (distinct i k h.symm).elim
        · obtain ⟨rfl,ht⟩ := decode _ _ _ _ h
          exact ⟨i,same i ((show k ≡ t [MOD d i] from ht).add_right 1)⟩
      · rintro ⟨i,rfl⟩
        exact ⟨v i k,⟨i,rfl⟩,Or.inr ⟨i,k,rfl,rfl⟩⟩
  let f (k : Fin p) := reach E s (k.val+1)
  have inj : Function.Injective f := by
    intro k j h
    have eqs : Set.range (fun i => v i k.val) = Set.range (fun i => v i j.val) :=
      (orbit _).symm.trans (h.trans (orbit _))
    have res (i : ι) : k.val ≡ j.val [MOD d i] := by
      obtain ⟨l,hl⟩ := eqs ▸ (Set.mem_range_self i : v i k.val ∈ Set.range (fun t => v t k.val))
      obtain ⟨rfl,hm⟩ := decode _ _ _ _ hl
      exact hm.symm
    have hz : k.val ≡ j.val [MOD p] := by
      rcases le_total k.val j.val with h | h
      · exact (Nat.modEq_iff_dvd' h).2 (period _ (fun i => (res i).dvd'))
      · exact ((Nat.modEq_iff_dvd' h).2 (period _ (fun i => (res i).symm.dvd'))).symm
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt k.isLt,Nat.mod_eq_of_lt j.isLt] using hz)
  have sub : Set.range f ⊆ Set.range (reach E s) := by rintro _ ⟨k,rfl⟩; exact ⟨_,rfl⟩
  have lo := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj] at lo
  have bounded : BddAbove {m : ℕ | ∃ (E : Fin n → Fin n → Prop) (s : Fin n), numDistinct E s = m} := by
    refine ⟨Nat.card (Set (Fin n)), ?_⟩
    rintro _ ⟨F,y,rfl⟩
    exact Set.ncard_le_card _
  exact (show p ≤ numDistinct E s by simpa [numDistinct] using lo).trans
    (le_csSup bounded ⟨E,s,rfl⟩)
end
section
open OMA.S_oeis_a157656
lemma outside (n : ℕ) (hn : n = 20 ∨ n = 21 ∨ 24 ≤ n) : (n-1)^2+2 < a n := by
  by_cases small : n ≤ 23
  · have h := cycle_bound (ι := Fin 4) ![3,4,5,7] (by decide) n 420
      (by simp [Fin.sum_univ_succ]; omega) (by
        intro t h
        exact (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h 0) (h 1)) (h 2)) (h 3)))
    rcases hn with rfl | rfl | hl <;> omega
  by_cases small₂ : n ≤ 29
  · have h := cycle_bound (ι := Fin 4) ![3,5,7,8] (by decide) n 840
      (by simp [Fin.sum_univ_succ]; omega) (by
        intro t h
        exact (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h 0) (h 1)) (h 2)) (h 3)))
    have hb : (n-1)^2 ≤ 28^2 := Nat.pow_le_pow_left (by omega) _
    omega
  by_cases small₃ : n ≤ 36
  · have h := cycle_bound (ι := Fin 5) ![2,3,5,7,11] (by decide) n 2310
      (by simp [Fin.sum_univ_succ]; omega) (by
        intro t h
        exact (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h 0) (h 1)) (h 2)) (h 3)) (h 4)))
    have hb : (n-1)^2 ≤ 35^2 := Nat.pow_le_pow_left (by omega) _
    omega
  let j := (n-1)/6 - 1
  have hj : 5 ≤ j := by dsimp [j]; omega
  have room : 1 + (2*j+1) + (2*j+2) + (2*j+3) ≤ n := by dsimp [j]; omega
  have hb : n-1 ≤ 6*j+11 := by dsimp [j]; omega
  have cop₁ : (2*j+1).Coprime (2*j+2) := by
    change Nat.Coprime (2*j+1) ((2*j+1)+1)
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have cop₂ : (2*j+1).Coprime (2*j+3) := by
    change Nat.Coprime (2*j+1) ((2*j+1)+2)
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ⟨j, by omega⟩)
  have cop₃ : (2*j+2).Coprime (2*j+3) := by
    change Nat.Coprime (2*j+2) ((2*j+2)+1)
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have h := cycle_bound (ι := Fin 3) ![2*j+1,2*j+2,2*j+3]
    (by intro i; fin_cases i <;> simp) n ((2*j+1)*(2*j+2)*(2*j+3))
    (by simpa [Fin.sum_univ_succ, Nat.add_assoc] using room) (by
      intro t h
      exact (cop₂.mul_left cop₃).mul_dvd_of_dvd_of_dvd (cop₁.mul_dvd_of_dvd_of_dvd (h 0) (h 1)) (h 2))
  have sq := Nat.pow_le_pow_left hb 2
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  rw [hk] at sq h
  nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]
end
section
open OMA.S_oeis_a157656
lemma shift_eq {n : ℕ} {E : Fin n → Fin n → Prop} {s : Fin n} {k l : ℕ}
    (h : reach E s k = reach E s l) (j : ℕ) : reach E s (k+j) = reach E s (l+j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact congrArg (fun Z : Set (Fin n) => {v | ∃ u ∈ Z, E u v}) ih
lemma last_change {n : ℕ} (E : Fin n → Fin n → Prop) (s : Fin n) (K : ℕ)
    (change : reach E s K ≠ reach E s (K+1))
    (fixed : reach E s (K+1) = reach E s (K+2)) : K+2 ≤ a n := by
  classical
  have constant (t : ℕ) (ht : K+1 ≤ t) : reach E s t = reach E s (K+1) := by
    induction t,ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have e := shift_eq fixed (t-(K+1))
      rw [show K+1+(t-(K+1))=t by omega, show K+2+(t-(K+1))=t+1 by omega] at e
      exact e.symm.trans ih
  let f (i : Fin (K+2)) := reach E s i.val
  have neq (i j : Fin (K+2)) (hij : i < j) : f i ≠ f j := by
    intro h
    have hi : i.val ≤ K := by omega
    have hs := shift_eq h (K-i.val)
    have a₁ : i.val + (K-i.val) = K := by omega
    have h₁ := constant (j.val+(K-i.val)) (by omega)
    exact change ((a₁ ▸ hs).trans h₁)
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (neq _ _ hij h).elim
    · exact hij
    · exact (neq _ _ hij h.symm).elim
  have sub : Set.range f ⊆ Set.range (reach E s) := by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩
  have lo := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj] at lo
  have bounded : BddAbove {m : ℕ | ∃ (F : Fin n → Fin n → Prop) (y : Fin n), numDistinct F y = m} := by
    refine ⟨Nat.card (Set (Fin n)), ?_⟩
    rintro _ ⟨F,y,rfl⟩
    exact Set.ncard_le_card _
  exact (show K+2 ≤ numDistinct E s by simpa [numDistinct] using lo).trans
    (le_csSup bounded ⟨E,s,rfl⟩)
end
section
open OMA.S_oeis_a157656
lemma known_lower (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 23) : (n-1)^2+2 ≤ a n := by
  rcases eq_or_lt_of_le hn with rfl | hn
  · let E : Fin 1 → Fin 1 → Prop := fun _ _ => False
    apply last_change E 0 0
    · intro h
      have h' : (0 : Fin 1) ∈ reach E 0 1 := h ▸ (Set.mem_singleton _)
      rcases h' with ⟨_,_,h'⟩
      exact h'
    · ext j
      simp [reach,E]
  let walkBits (m : ℕ) : ℕ → ℕ := Nat.rec 1 (fun _ u =>
    ((u <<< 1) % (2^m)) ||| (if u.testBit (m-1) then 3 else 0))
  let edges (m : ℕ) (i j : Fin m) : Prop :=
    (0 < j.val ∧ i.val = j.val-1) ∨ (i.val = m-1 ∧ j.val < 2)
  have bit_reach (n : ℕ) (hn : 0<n) (k : ℕ) (j : Fin n) :
      j ∈ reach (edges n) ⟨0,hn⟩ k ↔ (walkBits n k).testBit j.val = true := by
    induction k generalizing j with
    | zero =>
      change j = ⟨0,hn⟩ ↔ (1 : ℕ).testBit j.val = true
      rw [show (1:ℕ) = 2^0 from rfl, Nat.testBit_two_pow]
      simp [Fin.ext_iff,eq_comm]
    | succ k ih =>
      change (∃ i, i ∈ reach (edges n) ⟨0,hn⟩ k ∧ edges n i j) ↔ _
      change (∃ i, i ∈ reach (edges n) ⟨0,hn⟩ k ∧ edges n i j) ↔
        ((((walkBits n k <<< 1) % (2^n)) ||| (if (walkBits n k).testBit (n-1) then 3 else 0)).testBit j.val = true)
      simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, decide_eq_true j.isLt,
        Bool.true_and, Nat.testBit_shiftLeft, Bool.or_eq_true]
      split_ifs with h
      all_goals simp only [show (3:ℕ) = 2^2-1 from rfl, Nat.testBit_two_pow_sub_one,
        Nat.zero_testBit, decide_eq_true_eq, Bool.false_eq_true, or_false, Bool.and_eq_true,
        decide_eq_true_eq, edges] at *
      all_goals constructor
      all_goals first
      | rintro ⟨i,hi,hij⟩
        have b := (ih i).1 hi
        rcases hij with ⟨hj,hi⟩ | ⟨hi,hj⟩ <;> simp_all <;> omega
      | intro h₁
        first
        | obtain ⟨ht,hb⟩ | ht := h₁
          · exact ⟨⟨j.val-1,by omega⟩,(ih _).2 hb,Or.inl ⟨by omega,rfl⟩⟩
          · exact ⟨⟨n-1,by omega⟩,(ih _).2 h,Or.inr ⟨rfl,ht⟩⟩
        | obtain ⟨ht,hb⟩ := h₁
          exact ⟨⟨j.val-1,by omega⟩,(ih _).2 hb,Or.inl ⟨by omega,rfl⟩⟩
  let K := (n-1)^2
  let s : Fin n := ⟨0, by omega⟩
  have cert : (walkBits n K).testBit 0 = false ∧
      (walkBits n (K+1)).testBit 0 = true ∧ walkBits n (K+1) = walkBits n (K+2) := by
    dsimp [K]
    interval_cases n <;> decide +kernel
  apply last_change (edges n) s K
  · intro h
    have p := (bit_reach n (by omega) (K+1) s).2 cert.2.1
    rw [← h] at p
    have q := (bit_reach n (by omega) K s).1 p
    exact Bool.noConfusion (cert.1.symm.trans q)
  · ext j
    exact (bit_reach n (by omega) (K+1) j).trans (cert.2.2 ▸ (bit_reach n (by omega) (K+2) j).symm)
end
section
open OMA.S_oeis_a157656
def H1 : Prop := ∀ n ∈ Finset.Icc 1 19, ∀ (E : Fin n → Fin n → Prop) (s : Fin n),
  numDistinct E s ≤ (n-1)^2+2
def H2 : Prop := ∀ n ∈ ({22,23} : Finset ℕ), ∀ (E : Fin n → Fin n → Prop) (s : Fin n),
  numDistinct E s ≤ (n-1)^2+2
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157656.main := by
  intro h₁ h₂
  ext n
  simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_Icc,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn,eqn⟩
    by_contra! h
    have h' : n=20 ∨ n=21 ∨ 24≤n := by omega
    have lo := outside n h'
    omega
  · intro h
    have hn : 1 ≤ n := by omega
    have hu : n ≤ 23 := by omega
    refine ⟨hn, le_antisymm ?_ (known_lower n hn hu)⟩
    apply csSup_le
    · exact ⟨_,(fun _ _ => False),⟨0,by omega⟩,rfl⟩
    · rintro _ ⟨E,s,rfl⟩
      rcases h with hl | ha
      · exact h₁ n (Finset.mem_Icc.mpr hl) E s
      · exact h₂ n (by simpa using ha) E s
end
end OMA.R_oeis_a157656_R1
end
section
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
theorem reach_add (s v : Fin n) (i j : ℕ) :
    v ∈ reach E s (i + j) ↔ ∃ u ∈ reach E s i, v ∈ reach E u j := by
  induction j generalizing v with
  | zero => simp [reach]
  | succ j ih =>
    change (∃ w ∈ reach E s (i + j), E w v) ↔
      ∃ u ∈ reach E s i, ∃ w ∈ reach E u j, E w v
    constructor
    · rintro ⟨w, hw, hv⟩
      obtain ⟨u, hu, hwu⟩ := (ih w).mp hw
      exact ⟨u, hu, w, hwu, hv⟩
    · rintro ⟨u, hu, w, hw, hv⟩
      exact ⟨w, (ih w).mpr ⟨u, hu, hw⟩, hv⟩
theorem extend_eq (s : Fin n) {i j : ℕ} (h : reach E s i = reach E s j) (k : ℕ) :
    reach E s (i + k) = reach E s (j + k) := by
  ext v
  simp only [reach_add, h]
theorem bound_of_equal (s : Fin n) {i j : ℕ} (hlt : i < j)
    (heq : reach E s i = reach E s j) : numDistinct E s ≤ j := by
  classical
  have repr (k : ℕ) : ∃ t < j, reach E s t = reach E s k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < j
      · exact ⟨k, hk, rfl⟩
      · obtain ⟨t, ht, h⟩ := ih (i + (k - j)) (by omega)
        have e := extend_eq E s heq (k - j)
        rw [show j + (k - j) = k by omega] at e
        exact ⟨t, ht, h.trans e⟩
  have sub : Set.range (reach E s) ⊆ (Finset.range j).image (reach E s) := by
    rintro _ ⟨k,rfl⟩
    obtain ⟨t, ht, h⟩ := repr k
    exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, h⟩
  calc
    numDistinct E s ≤ _ := Set.ncard_le_ncard sub
    _ = ((Finset.range j).image (reach E s)).card := Set.ncard_coe_finset _
    _ ≤ (Finset.range j).card := Finset.card_image_le
    _ = j := Finset.card_range j
theorem nested (s : Fin n) {d : ℕ} (h : s ∈ reach E s d) (t : ℕ) :
    reach E s (t * d) ⊆ reach E s ((t + 1) * d) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  intro v hv
  exact (reach_add E s v d (t*d)).mpr ⟨s, h, hv⟩
theorem bounded_chain (s : Fin n) {d B : ℕ} (hr : s ∈ reach E s d)
    (cap : ∀ t, (reach E s (t*d)).ncard ≤ B) :
    ∃ t < B, reach E s (t*d) = reach E s ((t+1)*d) := by
  by_contra! bad
  have growth (t : ℕ) (ht : t ≤ B) : t + 1 ≤ (reach E s (t*d)).ncard := by
    induction t with
    | zero => simp [reach]
    | succ t ih =>
      have a := ih (by omega)
      have b := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨nested E s hr t, bad t (by omega)⟩)
      omega
  have := growth B le_rfl
  have := cap B
  omega
theorem cyclic_bound (s : Fin n) {d : ℕ} (hd : 0 < d) (hr : s ∈ reach E s d) :
    numDistinct E s ≤ n*d := by
  obtain ⟨t,ht,h⟩ := bounded_chain E s hr
    (B := n) (fun t => by simpa using Set.ncard_le_card (reach E s (t*d)))
  exact (bound_of_equal E s (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) hd) h).trans
    (Nat.mul_le_mul_right _ ht)
theorem short_return (s : Fin n) {d : ℕ} (hd : 0 < d) (hdn : d + 2 ≤ n)
    (hr : s ∈ reach E s d) : numDistinct E s ≤ (n-1)^2+2 := by
  have h := cyclic_bound E s hd hr
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdn
  apply h.trans
  rw [hk]
  have hn : d+2+k-1 = d+1+k := by omega
  rw [hn]
  nlinarith [Nat.zero_le (d*k), Nat.zero_le k]
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
def Repeats (s : Fin n) (t p : ℕ) : Prop := reach E s t = reach E s (t+p)
def TailPeriod (s : Fin n) (p : ℕ) : Prop := ∃ t, Repeats E s t p
def Cyclic (s : Fin n) : Prop := ∃ d, 0 < d ∧ s ∈ reach E s d
theorem repeats_later (s : Fin n) {t p : ℕ} (h : Repeats E s t p)
    {u : ℕ} (hu : t ≤ u) : Repeats E s u p := by
  have e := extend_eq E s h (u-t)
  unfold Repeats
  simpa only [show t + (u-t) = u by omega, show t+p+(u-t) = u+p by omega] using e
theorem repeats_multiple (s : Fin n) {t d : ℕ} (h : Repeats E s t d) (k : ℕ) :
    Repeats E s t (k*d) := by
  induction k with
  | zero => simp [Repeats]
  | succ k ih =>
    have e := repeats_later E s h (show t ≤ t+k*d by omega)
    unfold Repeats at *
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.trans e
theorem tail_from_repeat (s : Fin n) {t d p : ℕ} (hd : 0 < d)
    (h : Repeats E s t d) (hp : TailPeriod E s p) : Repeats E s t p := by
  obtain ⟨u, hu⟩ := hp
  have b : u ≤ t + u*d := by nlinarith
  have e := repeats_later E s hu b
  have h₁ := repeats_multiple E s h u
  have h₂ := extend_eq E s h₁ p
  exact h₁.trans (e.trans h₂.symm)
theorem closed_tail (s : Fin n) {d : ℕ} (hr : s ∈ reach E s d) : TailPeriod E s d := by
  obtain ⟨t, _, h⟩ := bounded_chain E s hr
    (B := n) (fun i => by simpa using Set.ncard_le_card (reach E s (i*d)))
  exact ⟨t*d, by simpa [Repeats, Nat.succ_mul] using h⟩
theorem tail_sub (s : Fin n) {p q : ℕ} (hq : q ≤ p)
    (hp : TailPeriod E s p) (hl : TailPeriod E s q) : TailPeriod E s (p-q) := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨u, hu⟩ := hl
  have a := repeats_later E s ht (show t ≤ max t u by omega)
  have b := repeats_later E s hu (show u ≤ max t u+(p-q) by omega)
  refine ⟨max t u, ?_⟩
  unfold Repeats at *
  rw [show max t u+(p-q)+q = max t u+p by omega] at b
  exact a.trans b.symm
noncomputable def period (s : Fin n) : ℕ := sInf {d | 0 < d ∧ TailPeriod E s d}
theorem period_spec (s : Fin n) (hc : Cyclic E s) :
    0 < period E s ∧ TailPeriod E s (period E s) := by
  obtain ⟨d, hd, hr⟩ := hc
  exact Nat.sInf_mem (show ({k | 0 < k ∧ TailPeriod E s k} : Set ℕ).Nonempty from
    ⟨d, hd, closed_tail E s hr⟩)
theorem period_dvd_tail (s : Fin n) (hc : Cyclic E s) (q : ℕ) (hq : TailPeriod E s q) :
    period E s ∣ q := by
  obtain ⟨hp, ht⟩ := period_spec E s hc
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq0 : q = 0
    · simp [hq0]
    have hle : period E s ≤ q := Nat.sInf_le (show q ∈ {k | 0 < k ∧ TailPeriod E s k} from
      ⟨by omega, hq⟩)
    have hdiv := ih (q-period E s) (by omega) (tail_sub E s hle hq ht)
    simpa only [Nat.sub_add_cancel hle] using dvd_add hdiv (dvd_refl (period E s))
theorem return_multiple (s : Fin n) {d : ℕ} (hr : s ∈ reach E s d) (k : ℕ) :
    s ∈ reach E s (k*d) := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    rw [Nat.succ_mul, reach_add]
    exact ⟨s, ih, hr⟩
theorem common_return_dvd_tail (s : Fin n) (hc : Cyclic E s) {b q : ℕ}
    (hb : ∀ k, s ∈ reach E s k → b ∣ k) (hq : TailPeriod E s q) : b ∣ q := by
  obtain ⟨t, ht⟩ := hq
  obtain ⟨d, hd, h⟩ := hc
  have hmul := return_multiple E s h t
  have eqn := repeats_later E s ht (show t ≤ t*d by nlinarith)
  have hfinal : s ∈ reach E s (t*d+q) := eqn ▸ hmul
  exact (Nat.dvd_add_iff_right (hb _ hmul)).mpr (hb _ hfinal)
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
def CanReach (v w : Fin n) : Prop := ∃ t, w ∈ reach E v t
theorem join_walk {u v w : Fin n} {i j : ℕ} (h : v ∈ reach E u i)
    (k : w ∈ reach E v j) : w ∈ reach E u (i+j) :=
  (reach_add E u w i j).mpr ⟨v,h,k⟩
theorem can_refl (v : Fin n) : CanReach E v v := ⟨0,by simp [reach]⟩
theorem can_trans {u v w : Fin n} (a : CanReach E u v) (b : CanReach E v w) :
    CanReach E u w := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨_,join_walk E hi hj⟩
def component (s : Fin n) : Set (Fin n) := {v | CanReach E s v ∧ CanReach E v s}
theorem component_self (s : Fin n) : s ∈ component E s := ⟨can_refl E s,can_refl E s⟩
theorem component_eq {s v : Fin n} (h : v ∈ component E s) : component E v = component E s := by
  obtain ⟨a,b⟩ := h
  ext w
  exact ⟨fun ⟨c,d⟩ => ⟨can_trans E a c,can_trans E d b⟩,
    fun ⟨c,d⟩ => ⟨can_trans E b c,can_trans E d a⟩⟩
theorem cyclic_of_mutual {s v : Fin n} (h : v ∈ component E s) (hc : Cyclic E s) :
    Cyclic E v := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  obtain ⟨d,hd,hr⟩ := hc
  exact ⟨b+d+a,by omega,join_walk E (join_walk E hb hr) ha⟩
theorem period_dvd_closed {s : Fin n} (hc : Cyclic E s) {k : ℕ} (h : s ∈ reach E s k) :
    period E s ∣ k := period_dvd_tail E s hc k (closed_tail E s h)
theorem period_dvd_mutual {s v : Fin n} (h : v ∈ component E s) (hc : Cyclic E s) :
    period E s ∣ period E v := by
  have hv := cyclic_of_mutual E h hc
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  apply common_return_dvd_tail E v hv _ (period_spec E v hv).2
  intro k hk
  have first := period_dvd_closed E hc (join_walk E ha hb)
  have second := period_dvd_closed E hc (join_walk E (join_walk E ha hk) hb)
  apply (Nat.dvd_add_iff_right first).mpr
  simpa only [Nat.add_assoc,Nat.add_comm k b] using second
theorem period_component {s v : Fin n} (h : v ∈ component E s) (hc : Cyclic E s) :
    period E s = period E v :=
  Nat.dvd_antisymm (period_dvd_mutual E h hc)
    (period_dvd_mutual E ⟨h.2,h.1⟩ (cyclic_of_mutual E h hc))
noncomputable def cycleLength (s : Fin n) : ℕ := sInf {k | 0 < k ∧ s ∈ reach E s k}
theorem cycle_spec {s : Fin n} (h : Cyclic E s) :
    0 < cycleLength E s ∧ s ∈ reach E s (cycleLength E s) := Nat.sInf_mem h
theorem cycle_min {s : Fin n} {d : ℕ} (hd : 0 < d) (h : s ∈ reach E s d) :
    cycleLength E s ≤ d := Nat.sInf_le (show d ∈ {k | 0 < k ∧ s ∈ reach E s k} from ⟨hd,h⟩)
theorem cycle_positions {s : Fin n} (h : Cyclic E s) :
    ∃ f : Fin (cycleLength E s) → Fin n, Function.Injective f ∧
      ∀ i : Fin (cycleLength E s), f i ∈ reach E s i ∧ s ∈ reach E (f i) (cycleLength E s-i) := by
  classical
  let d := cycleLength E s
  obtain ⟨hd,hr⟩ := cycle_spec E h
  have split (i : Fin d) : ∃ v ∈ reach E s i, s ∈ reach E v (d-i) := by
    apply (reach_add E s s i (d-i)).mp
    simpa only [Nat.add_sub_of_le (Nat.le_of_lt i.isLt)] using hr
  choose f hf hg using split
  refine ⟨f, ?_, fun i => ⟨hf i,hg i⟩⟩
  suffices strict : ∀ i j : Fin d, i < j → f i ≠ f j by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (strict i j h e)
    · exact h
    · exact False.elim (strict j i h e.symm)
  intro i j hij e
  have a := hf i
  rw [e] at a
  have walk := join_walk E a (hg j)
  have lt : i.val < j.val := hij
  have hj := j.isLt
  have shorter := cycle_min E (by omega : 0 < i.val + (d-j.val)) walk
  change d ≤ _ at shorter
  omega
theorem cycle_le_component {s : Fin n} (h : Cyclic E s) :
    cycleLength E s ≤ (component E s).ncard := by
  obtain ⟨f,inj,prop⟩ := cycle_positions E h
  let g (i : Fin (cycleLength E s)) : component E s :=
    ⟨f i, ⟨_,(prop i).1⟩, ⟨_,(prop i).2⟩⟩
  have hi : Function.Injective g := fun _ _ e => inj (congrArg Subtype.val e)
  simpa only [Nat.card_fin,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective g hi
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
theorem missing_classes {s : Fin n} (hc : Cyclic E s) (U : Set (Fin n))
    (hU : ∀ k, reach E s k ⊆ U) (t : ℕ) :
    (reach E s (t*cycleLength E s)).ncard ≤ U.ncard - period E s + 1 := by
  let d := cycleLength E s
  let b := period E s
  have hd : 0 < d := (cycle_spec E hc).1
  have hb : 0 < b := (period_spec E s hc).1
  have bd : b ∣ d := period_dvd_closed E hc (cycle_spec E hc).2
  have ble := Nat.le_of_dvd hd bd
  obtain ⟨f, inj, spec⟩ := cycle_positions E hc
  let pos (i : Fin (b-1)) : Fin d := ⟨i.val+1, by have := i.isLt; omega⟩
  have outside (i : Fin (b-1)) : f (pos i) ∉ reach E s (t*d) := by
    intro h
    have walk := join_walk E h (spec (pos i)).2
    have bw := period_dvd_closed E hc walk
    have bt : b ∣ t*d+d := dvd_add (dvd_mul_of_dvd_right bd t) bd
    have sub := Nat.dvd_sub bt bw
    change b ∣ t*d+d-(t*d+(d-(i.val+1))) at sub
    have hi := i.isLt
    rw [show t*d+d-(t*d+(d-(i.val+1))) = i.val+1 by omega] at sub
    have := Nat.le_of_dvd (by omega : 0 < i.val+1) sub
    omega
  let g (i : Fin (b-1)) : ↑(U \ reach E s (t*d)) :=
    ⟨f (pos i), hU _ (spec (pos i)).1, outside i⟩
  have hi : Function.Injective g := by
    intro i j e
    have ee : pos i = pos j := inj (congrArg Subtype.val e)
    exact Fin.ext (by have eq := congrArg Fin.val ee; simpa [pos] using eq)
  have lo := Nat.card_le_card_of_injective g hi
  rw [Nat.card_coe_set_eq, Set.ncard_sdiff (hU _), Nat.card_fin] at lo
  have le := Set.ncard_le_ncard (hU (t*d))
  change (reach E s (t*d)).ncard ≤ U.ncard-b+1
  omega
theorem component_clock {s : Fin n} (hc : Cyclic E s) (U : Set (Fin n))
    (hU : ∀ k, reach E s k ⊆ U) :
    Repeats E s ((U.ncard-period E s)*cycleLength E s) (period E s) := by
  obtain ⟨t,ht,he⟩ := bounded_chain E s (cycle_spec E hc).2 (missing_classes E hc U hU)
  have rep : Repeats E s (t*cycleLength E s) (cycleLength E s) := by
    simpa only [Repeats,Nat.succ_mul] using he
  have a := tail_from_repeat E s (cycle_spec E hc).1 rep (period_spec E s hc).2
  exact repeats_later E s a (Nat.mul_le_mul_right _ (by omega))
theorem cyclic_count {s : Fin n} (hc : Cyclic E s) :
    numDistinct E s ≤ (n-period E s)*cycleLength E s + period E s := by
  have p := (period_spec E s hc).1
  have h := component_clock E hc Set.univ (fun _ => Set.subset_univ _)
  simp only [Set.ncard_univ,Nat.card_fin] at h
  exact bound_of_equal E s (by omega) h
theorem bound_of_period_two {s : Fin n} (hc : Cyclic E s) (hb : 2 ≤ period E s) :
    numDistinct E s ≤ (n-1)^2+2 := by
  have d := (cycle_spec E hc).1
  have bd := Nat.le_of_dvd d (period_dvd_closed E hc (cycle_spec E hc).2)
  have dn := (cycle_le_component E hc).trans (by simpa using Set.ncard_le_card (component E s))
  apply (cyclic_count E hc).trans
  have ab := Nat.mul_le_mul_left (n-period E s) dn
  have hh : (n-period E s)+period E s=n := Nat.sub_add_cancel (bd.trans dn)
  have h1 : n-1+1=n := by omega
  have pos : 0 ≤ (period E s-2)*(n-1) := Nat.zero_le _
  have h2 : period E s-2+2=period E s := by omega
  nlinarith [Nat.mul_sub_left_distrib n (period E s) 2,
    congrArg (fun a => a*(n-1)) h2, congrArg (fun a => a*n) hh,
    congrArg (fun a => a*(period E s)) h1]
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
theorem trace_of_walk {u v : Fin n} {t : ℕ} (h : v ∈ reach E u t) :
    ∃ f : ℕ → Fin n, f 0 = u ∧ f t = v ∧ ∀ i < t, E (f i) (f (i+1)) := by
  induction t generalizing v with
  | zero =>
    have eq : v=u := by simpa [reach] using h
    exact ⟨fun _ => u, rfl, eq.symm, by omega⟩
  | succ t ih =>
    obtain ⟨w,hw,he⟩ := h
    obtain ⟨f,hu,hv,steps⟩ := ih hw
    let g (i : ℕ) := if i=t+1 then v else f i
    refine ⟨g,by simpa [g] using hu,by simp [g],?_⟩
    intro i hi
    by_cases a : i=t
    · subst i
      simpa [g,hv] using he
    · simpa [g,a,show i≠t+1 by omega,show i+1≠t+1 by omega] using steps i (by omega)
theorem trace_segment (f : ℕ → Fin n) {t : ℕ} (steps : ∀ i<t, E (f i) (f (i+1)))
    (l k : ℕ) (h : l+k ≤ t) : f (l+k) ∈ reach E (f l) k := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    exact ⟨f (l+k),ih (by omega),steps (l+k) (by omega)⟩
theorem trace_injective_until (f : ℕ → Fin n) {t : ℕ} (steps : ∀ i<t, E (f i) (f (i+1)))
    {k : ℕ} (hk : k ≤ t+1) (hacyclic : ∀ i<k, ¬ Cyclic E (f i)) :
    Function.Injective (fun i : Fin k => f i) := by
  suffices strict : ∀ i j : Fin k, i<j → f i ≠ f j by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (strict i j h e)
    · exact h
    · exact False.elim (strict j i h e.symm)
  intro i j h eqn
  have hi : i.val < j.val := h
  have hj := j.isLt
  have w := trace_segment E f steps i (j-i) (by omega)
  rw [show i.val+(j.val-i.val)=j.val by omega,←eqn] at w
  exact hacyclic i i.isLt ⟨_,by omega,w⟩
def acyclicVertices : Set (Fin n) := {v | ¬ Cyclic E v}
theorem first_entry {s v : Fin n} {k : ℕ} (h : v ∈ reach E s k)
    (hk : (acyclicVertices E).ncard ≤ k) :
    ∃ j ≤ (acyclicVertices E).ncard, ∃ u, u ∈ reach E s j ∧ Cyclic E u ∧
      v ∈ reach E u (k-j) := by
  classical
  obtain ⟨f,hs,hv,steps⟩ := trace_of_walk E h
  let z := (acyclicVertices E).ncard
  have ex : ∃ j ≤ z, Cyclic E (f j) := by
    by_contra! bad
    let g (i : Fin (z+1)) : acyclicVertices E := ⟨f i,bad i (by have := i.isLt; omega)⟩
    have hf := trace_injective_until E f steps (k:=z+1) (by dsimp [z]; omega)
      (fun i hi => bad i (by omega))
    have hg : Function.Injective g := fun i j e => hf (congrArg Subtype.val e)
    have lo := Nat.card_le_card_of_injective g hg
    rw [Nat.card_fin,Nat.card_coe_set_eq] at lo
    change z+1 ≤ z at lo
    omega
  obtain ⟨j,hj,hc⟩ := ex
  have first := trace_segment E f steps 0 j (by dsimp [z] at hj; omega)
  have last := trace_segment E f steps j (k-j) (by omega)
  have jk : j ≤ k := hj.trans hk
  refine ⟨j,hj,f j,?_,hc,?_⟩
  · simpa [hs] using first
  · simpa only [show j+(k-j)=k by omega,hv] using last
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
theorem full_from_steady {s : Fin n} {T d : ℕ} (hs : Repeats E s T 1)
    (hd : 0 < d) (hr : s ∈ reach E s d) {v : Fin n} (hw : CanReach E s v) :
    v ∈ reach E s T := by
  obtain ⟨j,hj⟩ := hw
  have w := join_walk E (return_multiple E s hr T) hj
  have le : T ≤ T*d+j := by nlinarith
  have eqn := repeats_multiple E s hs (T*d+j-T)
  unfold Repeats at eqn
  rw [Nat.mul_one,show T+(T*d+j-T)=T*d+j by omega] at eqn
  exact eqn.symm ▸ w
theorem primitive_via_cycle {s v : Fin n} (hc : Cyclic E s) (hp : period E s=1)
    (hall : ∀ w, w ∈ component E s) {j e : ℕ} (prefixWalk : v ∈ reach E s j)
    (he : 0 < e) (loopWalk : v ∈ reach E v e) :
    numDistinct E s ≤ j+(n-1)*e+1 := by
  have hvc := cyclic_of_mutual E (hall v) hc
  have hper : period E v = 1 := (period_component E (hall v) hc).symm.trans hp
  obtain ⟨k,kh,rep⟩ := bounded_chain E v loopWalk
    (B:=n) (fun t => by simpa using Set.ncard_le_card (reach E v (t*e)))
  have hr : Repeats E v (k*e) e := by simpa [Repeats,Nat.succ_mul] using rep
  have one := (period_spec E v hvc).2
  rw [hper] at one
  have steady := tail_from_repeat E v he hr one
  let T := (n-1)*e
  have st : Repeats E v T 1 := repeats_later E v steady (Nat.mul_le_mul_right _ (by omega))
  have allw (w : Fin n) : CanReach E v w := can_trans E (hall v).2 (hall w).1
  have full (k : ℕ) (hk : T ≤ k) : reach E s (j+k) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    exact join_walk E prefixWalk (full_from_steady E (repeats_later E v st hk) he loopWalk (allw w))
  apply bound_of_equal E s (i:=j+T) (by omega)
  rw [full T le_rfl, Nat.add_assoc, full (T+1) (by omega)]
theorem primitive_long {s : Fin n} (hc : Cyclic E s) (hp : period E s=1)
    (hd : cycleLength E s=n) : numDistinct E s ≤ (n-1)^2+2 := by
  classical
  have hn : 0 < n := by have := (cycle_spec E hc).1; omega
  have closed : s ∈ reach E s n := by simpa only [hd] using (cycle_spec E hc).2
  obtain ⟨f, fz, fn, steps⟩ := trace_of_walk E closed
  have seg (i j : ℕ) (hij : i≤j) (hj : j≤n) : f j ∈ reach E (f i) (j-i) := by
    simpa only [Nat.add_sub_of_le hij] using trace_segment E f steps i (j-i) (by omega)
  have pre (i : ℕ) (hi : i≤n) : f i ∈ reach E s i := by simpa [fz] using seg 0 i (by omega) hi
  have suf (i : ℕ) (hi : i≤n) : s ∈ reach E (f i) (n-i) := by simpa only [fn] using seg i n hi le_rfl
  let g (i : Fin n) := f i
  have different (i j : Fin n) (lt : i<j) : g i≠g j := by
    intro eqn
    have a := pre i (Nat.le_of_lt i.isLt)
    change f i=f j at eqn
    rw [eqn] at a
    have l : i.val<j.val := lt
    have jl := j.isLt
    have short := cycle_min E (by omega : 0 < i.val+(n-j.val))
      (join_walk E a (suf j (by omega)))
    omega
  have inj : Function.Injective g := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (different i j h e)
    · exact h
    · exact False.elim (different j i h e.symm)
  have sur : Function.Surjective g := Finite.surjective_of_injective inj
  have hall (w : Fin n) : w ∈ component E s := by
    obtain ⟨i,rfl⟩ := sur w
    exact ⟨⟨_,pre i (by omega)⟩,⟨_,suf i (by omega)⟩⟩
  by_cases extra : ∃ (i j : Fin n), E (g i) (g j) ∧
      j.val ≠ i.val+1 ∧ ¬(i.val+1=n ∧ j.val=0)
  · obtain ⟨i,j,edge,hsucc,hwrap⟩ := extra
    have il := i.isLt
    have jl := j.isLt
    have unit : f j ∈ reach E (f i) 1 := ⟨f i,by simp [reach],edge⟩
    have epos : 0 < i.val+1+(n-j.val) := by omega
    have min := cycle_min E epos (join_walk E (join_walk E (pre i (by omega)) unit) (suf j (by omega)))
    have ji : j.val ≤ i.val := by omega
    let e := i.val-j.val+1
    have lp : f j ∈ reach E (f j) e := join_walk E (seg j i ji (by omega)) unit
    have en : e≤n-1 := by dsimp [e]; omega
    have je : j.val+e≤n := by dsimp [e]; omega
    have ans := primitive_via_cycle E hc hp hall (pre j (by omega)) (show 0<e by dsimp [e];omega) lp
    have lb : j.val+(n-1)*e+1 ≤ (n-1)^2+2 := by
      by_cases h : n=1
      · omega
      have hmul := Nat.mul_le_mul_left (n-2) en
      have h1 : n-1=(n-2)+1 := by omega
      calc
        j.val+(n-1)*e+1 = (j.val+e)+(n-2)*e+1 := by rw [h1]; ring
        _ ≤ n+(n-2)*(n-1)+1 := by omega
        _ = (n-1)^2+2 := by rw [h1]; nlinarith only [show n=n-2+2 by omega]
    exact ans.trans lb
  · have singleton (k : ℕ) (hk : k≤n) : reach E s k = {f k} := by
      induction k with
      | zero => simp [reach,fz]
      | succ k ih =>
        let i : Fin n := ⟨k,by omega⟩
        ext w
        change (∃ u ∈ reach E s k, E u w) ↔ w=f (k+1)
        rw [ih (by omega)]
        simp only [Set.mem_singleton_iff, exists_eq_left]
        constructor
        · intro edge
          obtain ⟨j,eqn⟩ := sur w
          subst w
          have alt : j.val=k+1 ∨ (k+1=n ∧ j.val=0) := by
            by_contra! no
            exact extra ⟨i,j,edge,no.1,fun z => no.2 z.1 z.2⟩
          rcases alt with a|⟨a,b⟩
          · exact congrArg f a
          · change f j=f (k+1)
            rw [b,a,fn,fz]
        · rintro rfl
          exact steps k (by omega)
    have repeats : reach E s 0 = reach E s n := by rw [singleton n le_rfl,fn]; rfl
    have bound := bound_of_equal E s hn repeats
    apply bound.trans
    have hpred : n-1+1=n := by omega
    by_cases hn1 : n=1
    · omega
    have ht : 1 ≤ n-1 := by omega
    nlinarith [Nat.mul_le_mul_left (n-1) ht]
theorem cyclic_room {s : Fin n} (hc : Cyclic E s) : numDistinct E s ≤ (n-1)^2+2 := by
  have hp := (period_spec E s hc).1
  by_cases h : 2 ≤ period E s
  · exact bound_of_period_two E hc h
  have one : period E s = 1 := by omega
  have bound := cyclic_count E hc
  rw [one] at bound
  have dn := (cycle_le_component E hc).trans (by simpa using Set.ncard_le_card (component E s))
  by_cases full : cycleLength E s=n
  · exact primitive_long E hc one full
  have le := Nat.mul_le_mul_left (n-1) (show cycleLength E s ≤ n-1 by omega)
  nlinarith
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
noncomputable def blocks : Finset (Set (Fin n)) := by
  classical
  exact (Finset.univ.filter (Cyclic E)).image (component E)
theorem mem_blocks {C : Set (Fin n)} :
    C ∈ blocks E ↔ ∃ v, Cyclic E v ∧ component E v=C := by
  classical
  simp [blocks]
noncomputable def blockPeriod (C : Set (Fin n)) : ℕ := by
  classical
  exact if h : ∃ v, Cyclic E v ∧ component E v=C then period E h.choose else 1
theorem same_block_period {s : Fin n} (hc : Cyclic E s) :
    blockPeriod E (component E s)=period E s := by
  classical
  let good : ∃ v, Cyclic E v ∧ component E v=component E s := ⟨s,hc,rfl⟩
  simp only [blockPeriod,dif_pos good]
  have mem := component_self E good.choose
  rw [good.choose_spec.2] at mem
  exact (period_component E mem hc).symm
theorem block_properties {C : Set (Fin n)} (h : C∈blocks E) :
    0 < blockPeriod E C ∧ blockPeriod E C ≤ C.ncard := by
  obtain ⟨s,hc,rfl⟩ := (mem_blocks E).mp h
  rw [same_block_period E hc]
  exact ⟨(period_spec E s hc).1,(Nat.le_of_dvd (cycle_spec E hc).1
    (period_dvd_closed E hc (cycle_spec E hc).2)).trans (cycle_le_component E hc)⟩
theorem blocks_budget : (acyclicVertices E).ncard + ∑ C ∈ blocks E, C.ncard ≤ n := by
  classical
  let fin (C : Set (Fin n)) := C.toFinset
  have dis : ((blocks E : Finset (Set (Fin n))) : Set _).PairwiseDisjoint fin := by
    intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨s,hs,rfl⟩ := (mem_blocks E).mp hC
    obtain ⟨t,ht,rfl⟩ := (mem_blocks E).mp hD
    have a : v∈component E s := by simpa [fin] using hv
    have b : v∈component E t := by simpa [fin] using hw
    exact hne ((component_eq E a).symm.trans (component_eq E b))
  have subset : (blocks E).biUnion fin ⊆ ((acyclicVertices E)ᶜ).toFinset := by
    intro v hv
    obtain ⟨C,hm,hin⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨s,hs,rfl⟩ := (mem_blocks E).mp hm
    have h : v ∈ component E s := by simpa [fin] using hin
    apply Set.mem_toFinset.mpr
    exact fun hv => hv (cyclic_of_mutual E h hs)
  have cnt := Finset.card_le_card subset
  rw [Finset.card_biUnion dis] at cnt
  simp only [fin, ← Set.ncard_eq_toFinset_card'] at cnt
  have comp := Set.ncard_compl (acyclicVertices E)
  simp only [Nat.card_fin] at comp
  have ac := Set.ncard_le_card (acyclicVertices E)
  simp only [Nat.card_fin] at ac
  omega
theorem rest_budget {C : Set (Fin n)} (h : C∈blocks E) :
    ((((blocks E).erase C).toList.map (blockPeriod E)).sum +
      C.ncard + (acyclicVertices E).ncard ≤ n) := by
  classical
  rw [Finset.sum_map_toList]
  have hle := Finset.sum_le_sum (s:=(blocks E).erase C)
    (fun x hx => (block_properties E (Finset.mem_of_mem_erase hx)).2)
  calc
    _ ≤ ((blocks E).erase C).sum Set.ncard + C.ncard + (acyclicVertices E).ncard :=
      Nat.add_le_add_right (Nat.add_le_add_right hle _) _
    _ = (acyclicVertices E).ncard + (blocks E).sum Set.ncard := by
      rw [(blocks E).sum_erase_add Set.ncard h,Nat.add_comm]
    _ ≤ n := blocks_budget E
theorem fold_positive (ds : List ℕ) (h : ∀ x ∈ ds, 0<x) : 0 < ds.foldr Nat.lcm 1 := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    exact Nat.lcm_pos (h d (by simp)) (ih (fun x hx => h x (by simp [hx])))
theorem dvd_fold {d : ℕ} (ds : List ℕ) (hd : d∈ds) : d ∣ ds.foldr Nat.lcm 1 := by
  induction ds with
  | nil => simp at hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (ih h).trans (Nat.dvd_lcm_right _ _)
end UnaryLabyrinth
namespace UnaryLabyrinth
def admittedPeriods : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1]
  | 2 => [1, 2]
  | 3 => [1, 2, 3]
  | 4 => [1, 2, 3, 4]
  | 5 => [1, 2, 3, 4, 5, 6]
  | 6 => [1, 2, 3, 4, 5, 6]
  | 7 => [1, 2, 3, 4, 5, 6, 7, 10, 12]
  | 8 => [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15]
  | 9 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 20]
  | 10 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 20, 21, 30]
  | 11 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 24, 28, 30]
  | 12 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 24, 28, 30, 35, 42, 60]
  | 13 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 24, 28, 30, 35, 36, 40, 42, 60]
  | 14 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 45, 60, 70, 84]
  | 15 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 24, 26, 28, 30, 33, 35, 36, 40, 42, 44, 45, 56, 60, 70, 84, 105]
  | 16 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 26, 28, 30, 33, 35, 36, 39, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 84, 90, 105, 120, 140]
  | 17 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 28, 30, 33, 35, 36, 39, 40, 42, 44, 45, 52, 55, 56, 60, 63, 66, 70, 72, 84, 90, 105, 120, 140, 210]
  | 18 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 28, 30, 33, 35, 36, 39, 40, 42, 44, 45, 52, 55, 56, 60, 63, 65, 66, 70, 72, 77, 78, 84, 90, 105, 110, 120, 126, 132, 140, 168, 180, 210]
  | 19 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 30, 33, 34, 35, 36, 39, 40, 42, 44, 45, 48, 52, 55, 56, 60, 63, 65, 66, 70, 72, 77, 78, 84, 88, 90, 105, 110, 120, 126, 132, 140, 165, 168, 180, 210, 420]
  | 20 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 30, 33, 34, 35, 36, 39, 40, 42, 44, 45, 48, 51, 52, 55, 56, 60, 63, 65, 66, 70, 72, 77, 78, 84, 88, 90, 91, 99, 105, 110, 120, 126, 130, 132, 140, 154, 156, 165, 168, 180, 210, 220, 252, 280, 420]
  | 21 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 30, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 48, 51, 52, 55, 56, 60, 63, 65, 66, 68, 70, 72, 77, 78, 80, 84, 88, 90, 91, 99, 104, 105, 110, 120, 126, 130, 132, 140, 154, 156, 165, 168, 180, 195, 210, 220, 231, 252, 280, 315, 330, 420]
  | 22 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 30, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 48, 51, 52, 55, 56, 57, 60, 63, 65, 66, 68, 70, 72, 77, 78, 80, 84, 85, 88, 90, 91, 99, 102, 104, 105, 110, 117, 120, 126, 130, 132, 140, 154, 156, 165, 168, 180, 182, 195, 198, 210, 220, 231, 252, 260, 264, 280, 308, 315, 330, 360, 420]
  | _ => []
private theorem one_admitted (k : Fin 23) : 1 ∈ admittedPeriods k := by
  revert k
  decide +kernel
private theorem closure_cert : ((List.range 23).all fun k =>
    (List.range (k+1)).all fun d => (admittedPeriods (k-d)).all fun p =>
      decide (d=0) || (admittedPeriods k).contains (Nat.lcm d p)) = true := by
  decide +kernel
theorem periods_admitted (ds : List ℕ) (positive : ∀ x ∈ ds, 0 < x)
    (k : ℕ) (h : ds.sum ≤ k) (hk : k ≤ 22) :
    ds.foldr Nat.lcm 1 ∈ admittedPeriods k := by
  induction ds generalizing k with
  | nil => exact one_admitted ⟨k,by omega⟩
  | cons d ds ih =>
    have hd := positive d (by simp)
    have hh : d + ds.sum ≤ k := by simpa using h
    have a := ih (fun x hx => positive x (by simp [hx])) (k-d) (by omega) (by omega)
    have b := List.all_eq_true.mp closure_cert k (List.mem_range.mpr (by omega))
    have c := List.all_eq_true.mp b d (List.mem_range.mpr (by omega))
    have e := List.all_eq_true.mp c _ a
    simpa [show d ≠ 0 by omega] using e
private def admissibleCounts (N z h b : ℕ) (P : ℕ) : Bool :=
  decide (z + h*(N-b) + Nat.lcm b P ≤ N*N+1) ||
    (decide (N=21 ∨ N=22) && decide (Nat.lcm b P = 420))
private theorem profile_cert : (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,22] : List ℕ).all fun N =>
    (List.range N).all fun z => (List.range (N-z)).all fun h' =>
      (List.range (h'+1)).all fun b' => (admittedPeriods (N-z-(h'+1))).all fun P =>
        admissibleCounts N z (h'+1) (b'+1) P) = true := by decide +kernel
theorem profile_bound {N z h b : ℕ} (hN : 1 ≤ N ∧ (N ≤ 18 ∨ N = 21 ∨ N = 22))
    (hb : 0 < b) (hbh : b ≤ h) (hcost : z+h ≤ N)
    (ds : List ℕ) (hpos : ∀ x ∈ ds, 0 < x) (hds : ds.sum ≤ N-z-h) :
    z + h*(N-b) + Nat.lcm b (ds.foldr Nat.lcm 1) ≤ N*N+1 ∨
      ((N=21 ∨ N=22) ∧ Nat.lcm b (ds.foldr Nat.lcm 1) = 420) := by
  have hm : N ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,22] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨h',rfl⟩ : ∃ i, h = i+1 := ⟨h-1,by omega⟩
  obtain ⟨b',rfl⟩ : ∃ i, b = i+1 := ⟨b-1,by omega⟩
  have c₀ := List.all_eq_true.mp profile_cert N hm
  have c₁ := List.all_eq_true.mp c₀ z (List.mem_range.mpr (by omega))
  have c₂ := List.all_eq_true.mp c₁ h' (List.mem_range.mpr (by omega))
  have c₃ := List.all_eq_true.mp c₂ b' (List.mem_range.mpr (by omega))
  have p := periods_admitted ds hpos _ hds (by omega)
  simpa [admissibleCounts] using List.all_eq_true.mp c₃ _ p
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
theorem union_clock (s : Fin n) {S P : ℕ}
    (hyp : ∀ u, CanReach E s u → Cyclic E u → Repeats E u S P) :
    Repeats E s ((acyclicVertices E).ncard+S) P := by
  let z := (acyclicVertices E).ncard
  let T := z+S
  have expand (k : ℕ) (hk : z ≤ k) (v : Fin n) :
      v ∈ reach E s k ↔ ∃ j ≤ z, ∃ u, u ∈ reach E s j ∧ Cyclic E u ∧ v ∈ reach E u (k-j) := by
    refine ⟨fun h => first_entry E h hk,?_⟩
    rintro ⟨j,hj,u,hu,_,hv⟩
    simpa only [Nat.add_sub_of_le (hj.trans hk)] using join_walk E hu hv
  have by_row (j : ℕ) (hj : j≤z) (u : Fin n) (hu : u ∈ reach E s j) (hc : Cyclic E u) :
      reach E u (T-j) = reach E u (T+P-j) := by
    obtain eqn := repeats_later E u (hyp u ⟨j,hu⟩ hc) (show S ≤ T-j by dsimp [T];omega)
    unfold Repeats at eqn
    simpa only [show T-j+P=T+P-j by dsimp [T];omega] using eqn
  change reach E s T = reach E s (T+P)
  ext v
  rw [expand T (by dsimp [T];omega),expand (T+P) (by dsimp [T];omega)]
  constructor
  · rintro ⟨j,hj,u,hu,hc,hv⟩
    exact ⟨j,hj,u,hu,hc,by rwa [← by_row j hj u hu hc]⟩
  · rintro ⟨j,hj,u,hu,hc,hv⟩
    exact ⟨j,hj,u,hu,hc,by rwa [by_row j hj u hu hc]⟩
theorem clock_excluding_start {s u : Fin n} (hs : ¬ Cyclic E s) (h : CanReach E s u)
    (hc : Cyclic E u) :
    Repeats E u ((n-1-period E u)*cycleLength E u) (period E u) := by
  have outside : ∀ k, reach E u k ⊆ ({s} : Set (Fin n))ᶜ := by
    intro k v hv hvs
    have eq : v=s := hvs
    subst v
    exact hs (cyclic_of_mutual E (show s ∈ component E u from ⟨⟨k,hv⟩,h⟩) hc)
  have card := Set.ncard_compl ({s} : Set (Fin n))
  simp only [Set.ncard_singleton,Nat.card_fin] at card
  simpa only [card] using component_clock E hc _ outside
theorem no_cyclic_count {s : Fin n} (hex : ∀ u, ¬ Cyclic E u) :
    numDistinct E s ≤ (n-1)^2+2 := by
  have e := union_clock E s (S:=0) (P:=1) (fun u _ h => False.elim (hex u h))
  have le : (acyclicVertices E).ncard ≤ n := by simpa using Set.ncard_le_card (acyclicVertices E)
  have hn := s.isLt
  have hlt : 0 < n := by omega
  have out := bound_of_equal E s (Nat.lt_succ_self _) e
  apply out.trans
  simp only [Nat.add_zero]
  by_cases small : n ≤ 2
  · interval_cases n <;> omega
  have h1 : n-1+1=n := by omega
  nlinarith [Nat.mul_le_mul_left (n-1) (show 1 ≤ n-1 by omega)]
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
theorem small_acyclic {s : Fin n} (hs : ¬ Cyclic E s) (hn : n ≤ 19) :
    numDistinct E s ≤ (n-1)^2+2 := by
  classical
  by_cases exists_cycle : ∃ u, Cyclic E u
  · obtain ⟨v,hv⟩ := exists_cycle
    let N := n-1
    let Z := (acyclicVertices E).ncard
    have zpos : 0<Z := (Set.ncard_pos (Set.toFinite _)).mpr ⟨s,hs⟩
    have nonempty : (blocks E).Nonempty := ⟨component E v,(mem_blocks E).mpr ⟨v,hv,rfl⟩⟩
    let delay (C : Set (Fin n)) := (N-blockPeriod E C)*C.ncard
    obtain ⟨C,hC,slow⟩ := (blocks E).exists_max_image delay nonempty
    let b := blockPeriod E C
    let h := C.ncard
    let ds := ((blocks E).erase C).toList.map (blockPeriod E)
    let P := Nat.lcm b (ds.foldr Nat.lcm 1)
    obtain ⟨hb,hbh⟩ := block_properties E hC
    change 0<b at hb
    change b≤h at hbh
    have cost : ds.sum + h + Z ≤ n := rest_budget E hC
    have pos : ∀ x∈ds, 0<x := by
      intro x hx
      obtain ⟨D,hm,rfl⟩ := List.mem_map.mp hx
      have mem : D∈(blocks E).erase C := Finset.mem_toList.mp hm
      exact (block_properties E (Finset.mem_of_mem_erase mem)).1
    have ppos : 0<P := Nat.lcm_pos hb (fold_positive ds pos)
    have share (u : Fin n) (hu : Cyclic E u) : period E u ∣ P := by
      rw [← same_block_period E hu]
      by_cases eqn : component E u=C
      · rw [eqn]
        exact Nat.dvd_lcm_left _ _
      · have mem : component E u ∈ (blocks E).erase C := Finset.mem_erase.mpr
          ⟨eqn,(mem_blocks E).mpr ⟨u,hu,rfl⟩⟩
        exact (dvd_fold ds (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr mem,rfl⟩)).trans
          (Nat.dvd_lcm_right _ _)
    have clock (u : Fin n) (r : CanReach E s u) (hu : Cyclic E u) : Repeats E u (delay C) P := by
      have hclock := clock_excluding_start E hs r hu
      have hm := slow (component E u) ((mem_blocks E).mpr ⟨u,hu,rfl⟩)
      have ctime : (N-period E u)*cycleLength E u ≤ delay C := by
        apply le_trans (Nat.mul_le_mul_left _ (cycle_le_component E hu))
        simpa only [delay,same_block_period E hu] using hm
      have pclock := repeats_later E u hclock ctime
      obtain ⟨k,hk⟩ := share u hu
      rw [hk,Nat.mul_comm]
      exact repeats_multiple E u pclock k
    have step := union_clock E s clock
    have count := bound_of_equal E s (i:=Z+delay C) (Nat.lt_add_of_pos_right ppos) step
    have prof := profile_bound (N:=N) (z:=Z-1) (h:=h) (b:=b)
      (by dsimp [N];omega) hb hbh (by dsimp [N];omega) ds pos (by dsimp [N];omega)
    have small : N≤18 := by dsimp [N];omega
    have finite : Z-1 + h*(N-b) + P ≤ N*N+1 := prof.resolve_right (by omega)
    change numDistinct E s ≤ N^2+2
    change numDistinct E s ≤ Z + ((N-b)*h) + P at count
    rw [Nat.mul_comm (N-b) h] at count
    rw [pow_two]
    omega
  · exact no_cyclic_count E (by simpa using exists_cycle)
theorem small_rooms : OMA.R_oeis_a157656_R1.H1 := by
  intro n hn E s
  by_cases h : Cyclic E s
  · exact cyclic_room E h
  · exact small_acyclic E h (Finset.mem_Icc.mp hn).2
end UnaryLabyrinth
theorem sub_H1 : OMA.R_oeis_a157656_R1.H1 := UnaryLabyrinth.small_rooms
end
section
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
end UnaryLabyrinth
namespace UnaryLabyrinth
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
end UnaryLabyrinth
namespace UnaryLabyrinth
private def fitResidual (N z h b : ℕ) (P : ℕ) : Bool :=
  decide (z + h*(N-b) + Nat.lcm b P ≤ N*N+1) ||
    (decide (N=21 ∨ N=22) && decide (Nat.lcm b P = 420 ∧ z+h*(N-b)+210 ≤ N*N+1))
private theorem residual_cert : (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,22] : List ℕ).all fun N =>
    (List.range N).all fun z => (List.range (N-z)).all fun h' =>
      (List.range (h'+1)).all fun b' => (admittedPeriods (N-z-(h'+1))).all fun P =>
        fitResidual N z (h'+1) (b'+1) P) = true := by decide +kernel
theorem residual_bound {N z h b : ℕ} (hN : 1 ≤ N ∧ (N ≤ 18 ∨ N = 21 ∨ N = 22))
    (hb : 0 < b) (hbh : b ≤ h) (hcost : z+h ≤ N)
    (ds : List ℕ) (hpos : ∀ x ∈ ds, 0 < x) (hds : ds.sum ≤ N-z-h) :
    z + h*(N-b) + Nat.lcm b (ds.foldr Nat.lcm 1) ≤ N*N+1 ∨
      ((N=21 ∨ N=22) ∧ (Nat.lcm b (ds.foldr Nat.lcm 1) = 420 ∧ z+h*(N-b)+210 ≤ N*N+1)) := by
  have hm : N ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,22] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨h',rfl⟩ : ∃ i, h = i+1 := ⟨h-1,by omega⟩
  obtain ⟨b',rfl⟩ : ∃ i, b = i+1 := ⟨b-1,by omega⟩
  have c₀ := List.all_eq_true.mp residual_cert N hm
  have c₁ := List.all_eq_true.mp c₀ z (List.mem_range.mpr (by omega))
  have c₂ := List.all_eq_true.mp c₁ h' (List.mem_range.mpr (by omega))
  have c₃ := List.all_eq_true.mp c₂ b' (List.mem_range.mpr (by omega))
  have p := periods_admitted ds hpos _ hds (by omega)
  simpa [fitResidual] using List.all_eq_true.mp c₃ _ p
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
def Saturated (s v : Fin n) : Prop := ∃ t, ∀ k≥t, v∈reach E s k
theorem saturated_forward {s v w : Fin n} (hs : Saturated E s v) (hp : CanReach E v w) :
    Saturated E s w := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨j,hj⟩ := hp
  refine ⟨t+j,fun k hk => ?_⟩
  have step := join_walk E (ht (k-j) (by omega)) hj
  simpa only [Nat.sub_add_cancel (by omega : j≤k)] using step
theorem accessible_progression {s v : Fin n} (hs : Cyclic E s) (hv : CanReach E s v) :
    ∃ a, ∀ k, v ∈ reach E s (a+k*period E s) := by
  obtain ⟨d,hd,loop⟩ := hs
  obtain ⟨j,path⟩ := hv
  obtain ⟨T,r⟩ := (period_spec E s ⟨d,hd,loop⟩).2
  have rt := repeats_later E s r (show T≤T*d+j by nlinarith)
  have mem := join_walk E (return_multiple E s loop T) path
  refine ⟨T*d+j,fun k => ?_⟩
  rw [← show reach E s (T*d+j) = _ from repeats_multiple E s rt k]
  exact mem
theorem saturated_of_coprime {s u v : Fin n} (hs : CanReach E s u) (hp : CanReach E u v)
    (hu : Cyclic E u) (hv : Cyclic E v) (h₁ : 1<period E u) (h₂ : 1<period E v)
    (cop : (period E u).Coprime (period E v)) : Saturated E s v := by
  obtain ⟨j,hj⟩ := hs
  obtain ⟨a,ha⟩ := accessible_progression E hu hp
  obtain ⟨b,hb⟩ := accessible_progression E hv (can_refl E v)
  let c := period E u * period E v - period E u - period E v
  have fg := (frobeniusNumber_iff.mp (frobeniusNumber_pair cop h₁ h₂)).2
  refine ⟨j+a+b+c+1, fun k hk => ?_⟩
  have hlarge : c < k-(j+a+b) := by omega
  obtain ⟨i,l,hl⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp (fg _ hlarge)
  simp only [smul_eq_mul] at hl
  have w := join_walk E (join_walk E hj (ha i)) (hb l)
  have length_eq : (j+(a+i*period E u))+(b+l*period E v) = k := by
    have kle : j+a+b ≤ k := by omega
    omega
  rw [length_eq] at w
  exact w
theorem global_period_spec {s : Fin n} {P : ℕ} (hP : 0<P) (h : TailPeriod E s P) :
    0<period E s ∧ TailPeriod E s (period E s) := by
  exact Nat.sInf_mem (show ({q | 0<q ∧ TailPeriod E s q} : Set ℕ).Nonempty from ⟨P,hP,h⟩)
theorem global_period_dvd {s : Fin n} {P : ℕ} (hP : 0<P) (h : TailPeriod E s P)
    (q : ℕ) (hq : TailPeriod E s q) : period E s ∣ q := by
  obtain ⟨hp, ht⟩ := global_period_spec E hP h
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq0 : q = 0
    · simp [hq0]
    have hle : period E s ≤ q := Nat.sInf_le (show q ∈ {k | 0 < k ∧ TailPeriod E s k} from
      ⟨by omega, hq⟩)
    have hdiv := ih (q-period E s) (by omega) (tail_sub E s hle hq ht)
    simpa only [Nat.sub_add_cancel hle] using dvd_add hdiv (dvd_refl (period E s))
theorem tail_of_unsaturated (s : Fin n) (q : ℕ)
    (hyp : ∀ u, CanReach E s u → Cyclic E u → ¬ Saturated E s u → period E u ∣ q) :
    TailPeriod E s q := by
  classical
  let start (v : Fin n) := sInf {t | ∀ k≥t, v∈reach E s k}
  let sat := ∑ v, start v
  have large {v} (h : Saturated E s v) (k : ℕ) (hk : sat ≤ k) : v ∈ reach E s k := by
    have hh : ∀ k≥start v, v∈reach E s k := Nat.sInf_mem h
    have bound : start v ≤ sat := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    exact hh k (bound.trans hk)
  let z := (acyclicVertices E).ncard
  let T := z+n*n+sat
  have apply_row (j : ℕ) (hj : j≤z) (u : Fin n) (ru : u∈reach E s j) (hc : Cyclic E u)
      (hn : ¬ Saturated E s u) : reach E u (T-j) = reach E u (T+q-j) := by
    have st := component_clock E hc Set.univ (fun _ => Set.subset_univ _)
    simp only [Set.ncard_univ,Nat.card_fin] at st
    have dn := (cycle_le_component E hc).trans (by simpa using Set.ncard_le_card (component E u))
    have le := Nat.mul_le_mul (Nat.sub_le n (period E u)) dn
    have a := repeats_later E u st (show (n-period E u)*cycleLength E u ≤ T-j by dsimp [T];omega)
    obtain ⟨k,hd⟩ := hyp u ⟨j,ru⟩ hc hn
    have h := repeats_multiple E u a k
    unfold Repeats at h
    simpa only [show T-j+k*period E u=T+q-j by rw [hd,Nat.mul_comm (period E u) k];dsimp [T];omega] using h
  refine ⟨T,?_⟩
  change reach E s T = reach E s (T+q)
  ext v
  by_cases hs : Saturated E s v
  · exact ⟨fun _ => large hs _ (by dsimp [T];omega), fun _ => large hs _ (by dsimp [T];omega)⟩
  constructor
  · intro h
    obtain ⟨j,hj,u,ru,hc,rv⟩ := first_entry E h (show z≤T by dsimp [T];omega)
    have ns : ¬ Saturated E s u := fun a => hs (saturated_forward E a ⟨_,rv⟩)
    have eqn := apply_row j hj u ru hc ns
    rw [eqn] at rv
    have w := join_walk E ru rv
    simpa only [show j+(T+q-j)=T+q by dsimp [T];dsimp [z] at *;omega] using w
  · intro h
    obtain ⟨j,hj,u,ru,hc,rv⟩ := first_entry E h (show z≤T+q by dsimp [T];omega)
    have ns : ¬ Saturated E s u := fun a => hs (saturated_forward E a ⟨_,rv⟩)
    have eqn := apply_row j hj u ru hc ns
    rw [← eqn] at rv
    have w := join_walk E ru rv
    simpa only [show j+(T-j)=T by dsimp [T];dsimp [z] at *;omega] using w
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
def Witness (s : Fin n) (a : ℕ) : Prop :=
  ∃ v, CanReach E s v ∧ Cyclic E v ∧ ¬ Saturated E s v ∧ period E v=a
theorem cyclic_budget {s u : Fin n} (hs : ¬ Cyclic E s) (hc : Cyclic E u) :
    period E u ≤ n-1 := by
  have member := (mem_blocks E).mpr ⟨u,hc,rfl⟩
  have cost := rest_budget E member
  have zpos := (Set.ncard_pos (Set.toFinite _)).mpr (show (acyclicVertices E).Nonempty from ⟨s,hs⟩)
  have h := (block_properties E member).2
  rw [same_block_period E hc] at h
  omega
theorem divisible_witness {s : Fin n} (hs : ¬ Cyclic E s) (hn : n ≤ 23)
    (hp : period E s=420) (hP : TailPeriod E s 420) (d q : ℕ)
    (miss : ¬ 420 ∣ q) (covers : ∀ i : Fin 23, 0 < i.val → ¬ d ∣ i.val → i.val ∣ q) :
    ∃ a, Witness E s a ∧ 0 < a ∧ a ≤ 22 ∧ d ∣ a := by
  by_contra h
  apply miss
  rw [←hp]
  apply global_period_dvd E (by decide : 0 < 420) hP
  apply tail_of_unsaturated
  intro u acc cyc uns
  let a := period E u
  have pos : 0 < a := (period_spec E u cyc).1
  have bound := cyclic_budget E hs cyc
  have le : a ≤ 22 := by dsimp [a];omega
  exact covers ⟨a,by omega⟩ pos (fun hd => h ⟨a,⟨u,acc,cyc,uns,rfl⟩,pos,le,hd⟩)
theorem four_witnesses {s : Fin n} (hs : ¬ Cyclic E s) (hn : n ≤ 23)
    (hp : period E s=420) (hP : TailPeriod E s 420) :
    ∀ d ∈ ([3,4,5,7] : List ℕ), ∃ a, Witness E s a ∧ 0 < a ∧ a ≤ 22 ∧ d ∣ a := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact divisible_witness E hs hn hp hP 3 25865840 (by decide) (by decide +kernel)
  · exact divisible_witness E hs hn hp hP 4 29099070 (by decide) (by decide +kernel)
  · exact divisible_witness E hs hn hp hP 5 46558512 (by decide) (by decide +kernel)
  · exact divisible_witness E hs hn hp hP 7 33256080 (by decide) (by decide +kernel)
theorem witnesses_mass {s : Fin n} (A : Finset ℕ) (T : Set (Fin n))
    (which : ∀ i∈A, Witness E s i)
    (inside : ∀ i∈A, ∀ v, Witness E s i → Cyclic E v → period E v=i →
      CanReach E s v → ¬ Saturated E s v → component E v ⊆ T) : A.sum id ≤ T.ncard := by
  classical
  let f (i : ℕ) := if h : i∈A then (which i h).choose else s
  have prop (i) (hi : i∈A) : CanReach E s (f i) ∧ Cyclic E (f i) ∧
      ¬ Saturated E s (f i) ∧ period E (f i)=i := by
    simpa only [f,dif_pos hi] using (which i hi).choose_spec
  let F (i : ℕ) := (component E (f i)).toFinset
  have dis : (A : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have ci := component_eq E (Set.mem_toFinset.mp hv : v∈component E (f i))
    have cj := component_eq E (Set.mem_toFinset.mp hw : v∈component E (f j))
    have eq := congrArg (blockPeriod E) (ci.symm.trans cj)
    rw [same_block_period E (prop i hi).2.1, same_block_period E (prop j hj).2.1,
      (prop i hi).2.2.2,(prop j hj).2.2.2] at eq
    exact ne eq
  have sub : A.biUnion F ⊆ T.toFinset := by
    intro w hw
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨h₁,h₂,h₃,h₄⟩ := prop i hi
    exact Set.mem_toFinset.mpr (inside i hi (f i) (which i hi) h₂ h₄ h₁ h₃ (Set.mem_toFinset.mp hm))
  have cnt := Finset.card_le_card sub
  rw [Finset.card_biUnion dis] at cnt
  rw [Set.ncard_eq_toFinset_card']
  apply le_trans _ cnt
  apply Finset.sum_le_sum
  intro i hi
  have hh := (block_properties E ((mem_blocks E).mpr ⟨f i,(prop i hi).2.1,rfl⟩)).2
  simpa only [same_block_period E (prop i hi).2.1,(prop i hi).2.2.2,
    Set.ncard_eq_toFinset_card',F,id_eq] using hh
end UnaryLabyrinth
namespace UnaryLabyrinth
def possibleFactors (d : ℕ) := (List.range 23).filter fun i => decide (0 < i ∧ d ∣ i)
private theorem possible_of {d i : ℕ} (hi : 0 < i) (hle : i ≤ 22) (h : d ∣ i) :
    i∈possibleFactors d := by simp [possibleFactors,hi,h];omega
def witnessSet (a b c d : ℕ) : Finset ℕ := {a,b,c,d}
private def fitsReach (A : Finset ℕ) (N p h : ℕ) : Bool :=
  let other := (A.erase p).sum id
  let exclude := (A.filter fun q => p.Coprime q).sum id
  decide (N+1-other-h+(N-exclude-p)*h+420 ≤ N*N+2)
private theorem shape_check : ((possibleFactors 3).all fun a =>
    (possibleFactors 4).all fun b => (possibleFactors 5).all fun c =>
      (possibleFactors 7).all fun d =>
        let A := witnessSet a b c d
        ([21,22] : List ℕ).all fun N =>
          decide (N < A.sum id) || (List.range (N+1)).all fun p =>
            (List.range (N+1)).all fun h =>
              decide (p=0 ∨ h < p ∨ N < h+(A.erase p).sum id) || fitsReach A N p h) = true := by
  decide +kernel
theorem reach_shape {a b c d : ℕ} (ha : 0 < a ∧ a ≤ 22 ∧ 3 ∣ a) (hb : 0 < b ∧ b ≤ 22 ∧ 4 ∣ b)
    (hc : 0 < c ∧ c ≤ 22 ∧ 5 ∣ c) (hd : 0 < d ∧ d ≤ 22 ∧ 7 ∣ d)
    (N p h z : ℕ) (hN : N=21 ∨ N=22) (hp : 0 < p) (hph : p ≤ h) (hz : 0 < z)
    (mass : (witnessSet a b c d).sum id ≤ N)
    (cost : z+h+((witnessSet a b c d).erase p).sum id ≤ N+1) :
    z + (N-((witnessSet a b c d).filter fun q => p.Coprime q).sum id-p)*h + 420 ≤ N*N+2 := by
  let A := witnessSet a b c d
  have c0 := List.all_eq_true.mp shape_check a (possible_of ha.1 ha.2.1 ha.2.2)
  have c1 := List.all_eq_true.mp c0 b (possible_of hb.1 hb.2.1 hb.2.2)
  have c2 := List.all_eq_true.mp c1 c (possible_of hc.1 hc.2.1 hc.2.2)
  have c3 := List.all_eq_true.mp c2 d (possible_of hd.1 hd.2.1 hd.2.2)
  have c4 := List.all_eq_true.mp c3 N (by simpa using hN)
  simp only [Nat.not_lt.mpr mass,decide_false,Bool.false_or] at c4
  have c5 := List.all_eq_true.mp c4 p (List.mem_range.mpr (by omega))
  have c6 := List.all_eq_true.mp c5 h (List.mem_range.mpr (by omega))
  have valid : ¬(p=0 ∨ h < p ∨ N < h+(A.erase p).sum id) := by dsimp [A];omega
  change (decide (p=0 ∨ h < p ∨ N < h+(A.erase p).sum id) || fitsReach A N p h)=true at c6
  simp only [valid,decide_false,Bool.false_or,fitsReach,decide_eq_true_eq] at c6
  change z+h+(A.erase p).sum id ≤ N+1 at cost
  change z+(N-(A.filter fun q => p.Coprime q).sum id-p)*h+420 ≤ N*N+2
  omega
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
theorem saturated_of_one {s v : Fin n} (hp : CanReach E s v) (hv : Cyclic E v)
    (one : period E v = 1) : Saturated E s v := by
  obtain ⟨j,hj⟩ := hp
  obtain ⟨a,ha⟩ := accessible_progression E hv (can_refl E v)
  refine ⟨j+a,fun k hk => ?_⟩
  have w := join_walk E hj (ha (k-(j+a)))
  rw [one,Nat.mul_one] at w
  simpa only [show j+(a+(k-(j+a)))=k by omega] using w
theorem saturated_when_coprime {s u v : Fin n} (su : CanReach E s u) (uv : CanReach E u v)
    (uc : Cyclic E u) (vc : Cyclic E v) (cop : (period E u).Coprime (period E v)) :
    Saturated E s v := by
  have pu := (period_spec E u uc).1
  have pv := (period_spec E v vc).1
  by_cases ou : period E u=1
  · exact saturated_forward E (saturated_of_one E su uc ou) uv
  by_cases ov : period E v=1
  · exact saturated_of_one E (can_trans E su uv) vc ov
  exact saturated_of_coprime E su uv uc vc (by omega) (by omega) cop
theorem outside_start {s u : Fin n} (hs : ¬ Cyclic E s) (su : CanReach E s u) (uc : Cyclic E u) :
    ¬ CanReach E u s := fun back => hs (cyclic_of_mutual E (show s∈component E u from ⟨back,su⟩) uc)
theorem mass_outside {s : Fin n} (hs : ¬ Cyclic E s) (A : Finset ℕ) (w : ∀ i∈A, Witness E s i) :
    A.sum id ≤ n-1 := by
  have mass := witnesses_mass E A ({s} : Set (Fin n))ᶜ w (by
    intro i hi v _ vc _ _ _ y hy he
    have eq : y=s := he
    subst y
    exact hs (cyclic_of_mutual E hy vc))
  have card := Set.ncard_compl ({s} : Set (Fin n))
  simp only [Set.ncard_singleton,Nat.card_fin] at card
  rwa [card] at mass
theorem budget_others {s u : Fin n} (uc : Cyclic E u) (A : Finset ℕ) (w : ∀ i∈A, Witness E s i) :
    (acyclicVertices E).ncard + (component E u).ncard + (A.erase (period E u)).sum id ≤ n := by
  classical
  let T := acyclicVertices E ∪ component E u
  have dis : Disjoint (acyclicVertices E) (component E u) := Set.disjoint_left.mpr
    (fun _ ac h => ac (cyclic_of_mutual E h uc))
  have eq : T.ncard=(acyclicVertices E).ncard+(component E u).ncard := Set.ncard_union_eq dis
  have mass := witnesses_mass E (A.erase (period E u)) Tᶜ
    (fun i hi => w i (Finset.mem_of_mem_erase hi)) (by
      intro i hi v _ vc pi _ _ y hy he
      rcases he with ac|mem
      · exact ac (cyclic_of_mutual E hy vc)
      · have blk : component E v=component E u := (component_eq E hy).symm.trans (component_eq E mem)
        have p := congrArg (blockPeriod E) blk
        rw [same_block_period E vc,same_block_period E uc,pi] at p
        exact (Finset.ne_of_mem_erase hi) p)
  rw [Set.ncard_compl,Nat.card_fin,eq] at mass
  have lim := Set.ncard_le_card T
  rw [Nat.card_fin,eq] at lim
  omega
theorem budget_reachable {s u : Fin n} (hs : ¬ Cyclic E s) (su : CanReach E s u) (uc : Cyclic E u)
    (A : Finset ℕ) (w : ∀ i∈A, Witness E s i) :
    ({y | CanReach E u y} : Set (Fin n)).ncard +
      (A.filter fun q => (period E u).Coprime q).sum id ≤ n-1 := by
  classical
  let U : Set (Fin n) := {y | CanReach E u y}
  have no : s ∉ U := outside_start E hs su uc
  let B := A.filter fun q => (period E u).Coprime q
  have mass := witnesses_mass E B (insert s U)ᶜ (fun i hi => w i (Finset.mem_filter.mp hi).1) (by
    intro i hi v _ vc pi _ uns y hy ht
    rcases ht with he|mem
    · subst y
      exact hs (cyclic_of_mutual E hy vc)
    · have cp := (Finset.mem_filter.mp hi).2
      rw [← pi] at cp
      exact uns (saturated_when_coprime E su (can_trans E mem hy.2) uc vc cp))
  have lim := Set.ncard_le_card (insert s U)
  rw [Set.ncard_insert_of_notMem no,Nat.card_fin] at lim
  rw [Set.ncard_compl,Set.ncard_insert_of_notMem no,Nat.card_fin] at mass
  change U.ncard + B.sum id ≤ n-1
  omega
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
theorem large_period_bound {s : Fin n} (hs : ¬ Cyclic E s) (hn : n=22 ∨ n=23)
    (hp : period E s=420) (hP : TailPeriod E s 420)
    (share : ∀ u, Cyclic E u → period E u ∣ 420) :
    numDistinct E s ≤ (n-1)^2+2 := by
  classical
  have witness := four_witnesses E hs (by omega) hp hP
  obtain ⟨a,wa,ha⟩ := witness 3 (by decide)
  obtain ⟨b,wb,hb⟩ := witness 4 (by decide)
  obtain ⟨c,wc,hc⟩ := witness 5 (by decide)
  obtain ⟨d,wd,hd⟩ := witness 7 (by decide)
  let A := witnessSet a b c d
  have w (i : ℕ) (hi : i∈A) : Witness E s i := by
    simp only [A,witnessSet,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    exacts [wa,wb,wc,wd]
  let N := n-1
  let z := (acyclicVertices E).ncard
  have hz : 0<z := (Set.ncard_pos (Set.toFinite _)).mpr ⟨s,hs⟩
  have zle : z≤n := by simpa only [Nat.card_fin] using Set.ncard_le_card (acyclicVertices E)
  have mass := mass_outside E hs A w
  let S := N*N+2-420-z
  have clock (u) (su : CanReach E s u) (uc : Cyclic E u) : Repeats E u S 420 := by
    let p := period E u
    let h := (component E u).ncard
    let U := {y | CanReach E u y}
    have pos := (period_spec E u uc).1
    have ph := (block_properties E ((mem_blocks E).mpr ⟨u,uc,rfl⟩)).2
    rw [same_block_period E uc] at ph
    have cost := budget_others E (s:=s) uc A w
    have room := budget_reachable E hs su uc A w
    have fit := reach_shape ha hb hc hd N p h z (by dsimp [N];omega) pos ph hz mass
      (by change z+h+(A.erase p).sum id≤N+1; dsimp [N]; dsimp [h,p,z];omega)
    change z+(N-(A.filter fun q => p.Coprime q).sum id-p)*h+420≤N*N+2 at fit
    change U.ncard+(A.filter fun q => p.Coprime q).sum id≤N at room
    have lim : (U.ncard-p)*cycleLength E u ≤ (N-(A.filter fun q => p.Coprime q).sum id-p)*h :=
      Nat.mul_le_mul (by omega) (cycle_le_component E uc)
    have init := component_clock E uc U (fun k _ e => ⟨k,e⟩)
    have full := repeats_later E u init (show (U.ncard-p)*cycleLength E u≤S by dsimp [S];omega)
    obtain ⟨k,hk⟩ := share u uc
    have mult := repeats_multiple E u full k
    simpa only [hk,Nat.mul_comm] using mult
  have step := union_clock E s clock
  have num := bound_of_equal E s (i:=z+S) (show z+S<z+S+420 by omega) step
  change numDistinct E s ≤ N^2+2
  dsimp [S] at num
  have spare : z+420 ≤ N*N+2 := by
    dsimp only [N]
    rcases hn with he|he <;> rw [he] at zle ⊢ <;> norm_num <;> omega
  rw [pow_two]
  omega
end UnaryLabyrinth
namespace UnaryLabyrinth
open OMA.S_oeis_a157656
variable {n : ℕ} (E : Fin n → Fin n → Prop)
theorem last_acyclic {s : Fin n} (hs : ¬ Cyclic E s) (hn : n=22 ∨ n=23) :
    numDistinct E s ≤ (n-1)^2+2 := by
  classical
  by_cases exists_cycle : ∃ u, Cyclic E u
  · obtain ⟨v,hv⟩ := exists_cycle
    let N := n-1
    let Z := (acyclicVertices E).ncard
    have zpos : 0<Z := (Set.ncard_pos (Set.toFinite _)).mpr ⟨s,hs⟩
    have nonempty : (blocks E).Nonempty := ⟨component E v,(mem_blocks E).mpr ⟨v,hv,rfl⟩⟩
    let delay (C : Set (Fin n)) := (N-blockPeriod E C)*C.ncard
    obtain ⟨C,hC,slow⟩ := (blocks E).exists_max_image delay nonempty
    let b := blockPeriod E C
    let h := C.ncard
    let ds := ((blocks E).erase C).toList.map (blockPeriod E)
    let P := Nat.lcm b (ds.foldr Nat.lcm 1)
    obtain ⟨hb,hbh⟩ := block_properties E hC
    change 0<b at hb
    change b≤h at hbh
    have cost : ds.sum + h + Z ≤ n := rest_budget E hC
    have pos : ∀ x∈ds, 0<x := by
      intro x hx
      obtain ⟨D,hm,rfl⟩ := List.mem_map.mp hx
      have mem : D∈(blocks E).erase C := Finset.mem_toList.mp hm
      exact (block_properties E (Finset.mem_of_mem_erase mem)).1
    have ppos : 0<P := Nat.lcm_pos hb (fold_positive ds pos)
    have share (u : Fin n) (hu : Cyclic E u) : period E u ∣ P := by
      rw [← same_block_period E hu]
      by_cases eqn : component E u=C
      · rw [eqn]
        exact Nat.dvd_lcm_left _ _
      · have mem : component E u ∈ (blocks E).erase C := Finset.mem_erase.mpr
          ⟨eqn,(mem_blocks E).mpr ⟨u,hu,rfl⟩⟩
        exact (dvd_fold ds (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr mem,rfl⟩)).trans
          (Nat.dvd_lcm_right _ _)
    have clock (u : Fin n) (r : CanReach E s u) (hu : Cyclic E u) : Repeats E u (delay C) P := by
      have hclock := clock_excluding_start E hs r hu
      have hm := slow (component E u) ((mem_blocks E).mpr ⟨u,hu,rfl⟩)
      have ctime : (N-period E u)*cycleLength E u ≤ delay C := by
        apply le_trans (Nat.mul_le_mul_left _ (cycle_le_component E hu))
        simpa only [delay,same_block_period E hu] using hm
      have pclock := repeats_later E u hclock ctime
      obtain ⟨k,hk⟩ := share u hu
      rw [hk,Nat.mul_comm]
      exact repeats_multiple E u pclock k
    have step := union_clock E s clock
    have count := bound_of_equal E s (i:=Z+delay C) (Nat.lt_add_of_pos_right ppos) step
    have prof := residual_bound (N:=N) (z:=Z-1) (h:=h) (b:=b)
      (by dsimp [N];omega) hb hbh (by dsimp [N];omega) ds pos (by dsimp [N];omega)
    change numDistinct E s ≤ N^2+2
    rw [pow_two]
    change numDistinct E s ≤ Z+((N-b)*h)+P at count
    rw [Nat.mul_comm (N-b) h] at count
    rcases prof with good|⟨_,eqP,small⟩
    · change Z-1+h*(N-b)+P ≤ N*N+1 at good
      omega
    · change P=420 at eqP
      have tail : TailPeriod E s 420 := ⟨_,eqP ▸ step⟩
      have gp := global_period_spec E (by decide : 0<420) tail
      have dv := global_period_dvd E (by decide : 0<420) tail _ tail
      by_cases exactP : period E s=420
      · simpa only [N,pow_two] using large_period_bound E hs hn exactP tail (fun u hu => eqP ▸ share u hu)
      · have less : period E s≤210 := by
          obtain ⟨x,hx⟩ := dv
          have hx2 : 2≤x := by
            by_contra! bad
            interval_cases x <;> simp_all
          nlinarith [Nat.mul_le_mul_left (period E s) hx2]
        have eqn := tail_from_repeat E s ppos step gp.2
        have num := bound_of_equal E s (i:=Z+delay C) (Nat.lt_add_of_pos_right gp.1) eqn
        change numDistinct E s ≤ Z+((N-b)*h)+period E s at num
        rw [Nat.mul_comm (N-b) h] at num
        omega
  · exact no_cyclic_count E (by simpa using exists_cycle)
theorem last_rooms : OMA.R_oeis_a157656_R1.H2 := by
  intro n hn E s
  by_cases h : Cyclic E s
  · exact cyclic_room E h
  · exact last_acyclic E h (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hn)
end UnaryLabyrinth
theorem sub_H2 : OMA.R_oeis_a157656_R1.H2 := UnaryLabyrinth.last_rooms
end
theorem OMA.solution : type_of% @OMA.S_oeis_a157656.main :=
  OMA.R_oeis_a157656_R1.main sub_H1 sub_H2
