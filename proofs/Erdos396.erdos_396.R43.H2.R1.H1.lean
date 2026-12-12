import OMAReductions.R_Erdos396_erdos_396_R43_H2_R1

/-! Counting exceptional valuations and missing carry blocks. -/
open Finset
namespace SmallBlocks

open scoped Classical in
noncomputable def count (P : ℕ → Prop) (N : ℕ) :=
  #((range (N+1)).filter P)

open scoped Classical in
def Bound (P : ℕ → Prop) (D : ℕ) := ∃ B : ℕ, ∀ N ≥ B, D * count P N ≤ N

def Thin (P : ℕ → Prop) := ∀ D, Bound P D

lemma combine (D : ℕ) (P Q R : ℕ → Prop) (hp : Bound P (2*D)) (hq : Bound Q (2*D))
    (h : ∀ n, R n → P n ∨ Q n) : Bound R D := by
  classical
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  refine ⟨max a b, fun N hn => ?_⟩
  have hc : count R N ≤ count P N + count Q N := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro n hn'
    obtain ⟨hi,hr⟩ := mem_filter.mp hn'
    rcases h n hr with hp' | hq'
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hp'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hq'⟩)
  have u := Nat.mul_le_mul_left D hc
  rw [Nat.mul_add] at u
  specialize ha N (by omega)
  specialize hb N (by omega)
  rw [Nat.mul_assoc] at ha hb
  omega

lemma emptyThin (P : ℕ → Prop) (h : ∀ n, ¬ P n) : Thin P := by
  classical
  intro D
  exact ⟨0, fun N _ => by simp [count,h]⟩

lemma sparse (P : ℕ → Prop) (q : ℕ) (hq : 1 < q)
    (h : ∀ n, P n → n % q < q-1 ∧ P (n/q)) : Thin P := by
  classical
  let a := q-1
  have eq : q = a+1 := by unfold a; omega
  have step (N : ℕ) : count P N ≤ a * count P (N/q) := by
    unfold count
    rw [← card_range a, ← card_product]
    apply card_le_card_of_injOn (fun n => (n%q,n/q))
    · intro n hn
      obtain ⟨hi,hp⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨mem_range.mpr (h n hp).1, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (Nat.le_of_lt_succ (mem_range.mp hi)))), (h n hp).2⟩⟩
    · intro n _ m _ he
      obtain ⟨u,v⟩ := Prod.mk.inj he
      simpa only [u,v,Nat.mod_add_div] using (Nat.mod_add_div n q).symm
  have iter (r N : ℕ) : count P N ≤ a^r * (N/q^r+1) := by
    induction r generalizing N with
    | zero =>
      simp only [pow_zero, Nat.div_one, one_mul]
      exact (card_filter_le _ _).trans_eq (card_range _)
    | succ r ih =>
      apply (step N).trans
      have u := Nat.mul_le_mul_left a (ih (N/q))
      rwa [Nat.div_div_eq_div_mul, ← pow_succ', ← mul_assoc, ← pow_succ'] at u
  have ratio (r : ℕ) : r * a^r ≤ a * q^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have u := Nat.mul_le_mul_right a ih
      have v := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (show a ≤ q by omega) r)
      rw [pow_succ,pow_succ]
      nth_rw 2 [eq]
      nlinarith only [u,v]
  intro D
  let r := 2*D*a
  have hr : 2*D*a^r ≤ q^r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
    convert ratio r using 1
    unfold r
    ring
  refine ⟨q^r, fun N hn => ?_⟩
  have u := Nat.mul_le_mul_left (2*D) (iter r N)
  rw [← mul_assoc] at u
  have v := u.trans (Nat.mul_le_mul_right _ hr)
  rw [mul_add, mul_one, mul_assoc 2] at v
  have w := Nat.mul_div_le N (q^r)
  omega

def digits (p n : ℕ) :=
  (Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j)

lemma digitMem (p n j : ℕ) (hp : 1 < p) (hj : 1 ≤ j)
    (h : p^j ≤ 2*(n%p^j)) : j ∈ digits p n := by
  have u := Nat.le_log_of_pow_le hp (h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,by omega⟩,h⟩

lemma few (p t : ℕ) (hp : 1 < p) (ht : 0 < t) :
    Thin (fun n => #(digits p n) < t) := by
  have big (j : ℕ) (hj : 1 ≤ j) : 1 < p^j :=
    hp.trans_le (by simpa using Nat.pow_le_pow_right (by omega : p > 0) hj)
  apply sparse _ (p^t) (big t ht)
  intro n hn
  change #(digits p n) < t at hn
  constructor
  · by_contra! he
    have u := Nat.mod_lt n (show 0 < p^t by have := big t ht; omega)
    have v : n % p^t + 1 = p^t := by omega
    have sub : Ico 1 (t+1) ⊆ digits p n := by
      intro j hj
      obtain ⟨lo,hi⟩ := mem_Ico.mp hj
      apply digitMem _ _ _ hp lo
      have d := pow_dvd_pow p (show j ≤ t by omega)
      have z : (n % p^j + 1) % p^j = 0 := by
        rw [← Nat.mod_mod_of_dvd n d, Nat.mod_add_mod, v, Nat.mod_eq_zero_of_dvd d]
      have b := big j lo
      by_contra! hlt
      rw [Nat.mod_eq_of_lt (by omega)] at z
      omega
    have := card_le_card sub
    simp at this
    omega
  · apply lt_of_le_of_lt _ hn
    apply card_le_card_of_injOn (fun j => t+j)
    · intro j hj
      obtain ⟨hi,hu⟩ := mem_filter.mp (show j ∈ digits p (n/p^t) from hj)
      have lo := (mem_Ico.mp hi).1
      apply digitMem p n (t+j) hp (by omega)
      rw [pow_add, Nat.mod_mul]
      have := Nat.mul_le_mul_left (p^t) hu
      linarith only [this, Nat.zero_le (n % p^t)]
    · intro i _ j _ he
      exact Nat.add_left_cancel he


open scoped Classical in
lemma unpack (P : ℕ → Prop) (N : ℕ) {n : ℕ}
    (h : n ∈ (range (N+1)).filter P) : n ∈ range (N+1) ∧ P n := mem_filter.mp h

lemma tailBound (p k D : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, Bound (fun n => k ≤ n ∧ t < (n.descFactorial k).factorization p) D := by
  classical
  induction k generalizing D with
  | zero =>
    exact ⟨0, emptyThin _ (by simp) D⟩
  | succ k ih =>
    obtain ⟨t,h⟩ := ih (2*D)
    let e := 2*D
    let P := fun n : ℕ => k < n ∧ p^e ∣ n-k
    have b : Bound P (2*D) := by
      refine ⟨0, fun N _ => ?_⟩
      have c : count P N ≤ N/p^e := by
        rw [← card_range (N/p^e)]
        apply card_le_card_of_injOn (fun n => (n-k)/p^e-1)
        · intro n hn
          obtain ⟨hi,hk,hd⟩ := unpack P N hn
          have u := Nat.div_le_div_right (c := p^e)
            (show n-k ≤ N by have := mem_range.mp hi; omega)
          have v := Nat.mul_div_cancel' hd
          apply mem_range.mpr
          change (n-k)/p^e-1 < N/p^e
          exact lt_of_lt_of_le (Nat.sub_lt (Nat.div_pos (Nat.le_of_dvd (by omega) hd)
            (pow_pos hp.pos _)) Nat.one_pos) u
        · intro n hn m hm he
          obtain ⟨_,hk,hd⟩ := unpack P N hn
          obtain ⟨_,hl,hf⟩ := unpack P N hm
          dsimp only at he
          have u := Nat.mul_div_cancel' hd
          have v := Nat.mul_div_cancel' hf
          have pos (x : ℕ) (hx : k < x) (d : p^e ∣ x-k) : 0 < (x-k)/p^e :=
            Nat.div_pos (Nat.le_of_dvd (by omega) d) (pow_pos hp.pos _)
          have := pos n hk hd
          have := pos m hl hf
          have w := congrArg (p^e * ·) (show (n-k)/p^e = (m-k)/p^e by omega)
          change p^e * ((n-k)/p^e) = p^e * ((m-k)/p^e) at w
          rw [u,v] at w
          omega
      exact (Nat.mul_le_mul (Nat.lt_pow_self hp.one_lt).le c).trans (Nat.mul_div_le _ _)
    refine ⟨e+t, combine D _ _ _ b h ?_⟩
    rintro n ⟨hn,hv⟩
    have nz : n-k ≠ 0 := by omega
    rw [Nat.descFactorial_succ, Nat.factorization_mul nz
      (Nat.descFactorial_pos.mpr (by omega)).ne', Finsupp.add_apply] at hv
    by_cases he : e ≤ (n-k).factorization p
    · exact Or.inl ⟨by omega, (hp.pow_dvd_iff_le_factorization nz).mpr he⟩
    · exact Or.inr ⟨by omega,by omega⟩

def bad (k m n : ℕ) := k < n ∧ ∃ p : ℕ, p.Prime ∧ p ≤ m ∧
  ¬ (n.descFactorial (k+1)).factorization p ≤ #(digits p n)

lemma allThin (k m : ℕ) : Thin (bad k m) := by
  induction m with
  | zero =>
    apply emptyThin
    rintro n ⟨_,p,hp,h,_⟩
    exact hp.pos.not_ge h
  | succ m ih =>
    intro D
    let P := fun n : ℕ => (m+1).Prime ∧ k < n ∧
      ¬ (n.descFactorial (k+1)).factorization (m+1) ≤ #(digits (m+1) n)
    have b : Bound P (2*D) := by
      by_cases hp : (m+1).Prime
      · obtain ⟨t,h⟩ := tailBound (m+1) (k+1) (2*(2*D)) hp
        apply combine (2*D) _ _ _ h (few (m+1) (t+1) hp.one_lt (by omega) _)
        rintro n ⟨_,hn,hv⟩
        by_cases ht : t < (n.descFactorial (k+1)).factorization (m+1)
        · exact Or.inl ⟨hn,ht⟩
        · exact Or.inr (by omega)
      · exact emptyThin P (fun _ h => hp h.1) _
    apply combine D _ _ _ (ih _) b
    rintro n ⟨hn,p,hp,hl,hv⟩
    rcases hl.eq_or_lt with rfl | lt
    · exact Or.inr ⟨hp,hn,hv⟩
    · exact Or.inl ⟨hn,p,hp,by omega,hv⟩

end SmallBlocks

open SmallBlocks in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R43_H2_R1.H1 := by
  classical
  intro k D
  obtain ⟨B,h⟩ := allThin k (k+1) D
  refine ⟨B, fun N hn => le_trans (Nat.mul_le_mul_left D (card_le_card ?_)) (h N hn)⟩
  intro n hmem
  obtain ⟨hi,hp⟩ := mem_filter.mp hmem
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),lo,hp⟩
