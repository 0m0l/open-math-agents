import OMAStatements.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set

-- Credit: @a458312
-- Source: https://github.com/alchemist2014/left-to-solve-research/releases/tag/unique-products-and-sums-v3

/-!
The ray argument and reconstruction are from Jamar Johnson's work on
unique representations. Translate the least element to zero and remove
a common scale. Positive singleton sums generate all the marks.
The first two steps control very small lists. The remaining step asks
for a finite, checkable obstruction for each larger primitive list.
There is no uniform bound on the search length assumed here.
-/

namespace OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1
open OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set Finset
noncomputable section
open scoped Classical

/-- A short relation on each singleton ray, with no finiteness assumption. -/
def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → (∀ n : ℕ, r A n ≤ 2) →
    ∀ e : ℕ, 0 < e → r A e = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧
        k * e ∈ AddSubmonoid.closure {q : ℕ | 0 < q ∧ r A q = 1 ∧ q ≠ e}

/-- Two positive singleton sums in primitive coordinates. -/
def H2 : Prop :=
  ∀ q p : ℕ, 1 ≤ q → q < p → p ≤ 9 → Nat.Coprime p q →
    ∀ A : Set ℕ, 0 ∈ A → (∀ n : ℕ, r A n ≤ 2) →
      (∀ i : ℕ, 0 < i → (r A i = 1 ↔ i = q ∨ i = p)) → A.Finite

/-- Finite certificates for the remaining lists. At stage j, count positive
pairs with smaller summand a. Their parity and the label bit determine whether
to include j. A certificate ends in a third pair at some sum, or a gap
long enough that no new mark can start. -/
def H3 : Prop :=
  ∀ E : Finset ℕ, 3 ≤ E.card → (∀ e ∈ E, 0 < e) →
    (∀ d : ℕ, (∀ e ∈ E, d ∣ e) → d = 1) →
    (∀ e ∈ E, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧
      k * e ∈ AddSubmonoid.closure (↑(E.erase e) : Set ℕ)) →
    ∃ (t : ℕ) (s : Finset ℕ),
      (∀ a ∈ s, 0 < a ∧ a ≤ t) ∧
      (∀ j : ℕ, 0 < j → j ≤ t → (j ∈ s ↔
        (s.filter (fun a => 1 ≤ a ∧ a ≤ j / 2 ∧ j-a ∈ s)).card % 2 =
          if j ∈ E then 0 else 1)) ∧
      ((∃ n : ℕ, n ≤ 2*t ∧
          2 < (s.filter (fun a => 1 ≤ a ∧ a ≤ n / 2 ∧ n-a ∈ s)).card +
            (if n ∈ s then 1 else 0)) ∨
        ((∀ e ∈ E, e ≤ t) ∧ (∀ b ∈ s, 2*b ≤ t)))

lemma lower_count (A : Set ℕ) (n : ℕ) :
    r A n = ((Icc 0 (n / 2)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card := by
  rw [← Set.ncard_coe_finset]
  unfold r
  refine Set.ncard_congr (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a,b⟩ ⟨ha,hb,hle,he⟩
    change a ≤ b at hle
    change a + b = n at he
    change a ∈ (Icc 0 (n / 2)).filter (fun i => i ∈ A ∧ n - i ∈ A)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ha, by rwa [show n-a=b by omega]⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩ ⟨_,_,_,ha⟩ ⟨_,_,_,hx⟩ h
    change a + b = n at ha
    change x + y = n at hx
    change a = x at h
    exact Prod.ext h (show b=y by omega)
  · intro a ha
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp ha
    obtain ⟨_,hle⟩ := mem_Icc.mp hl
    exact ⟨(a,n-a), ⟨ha,hb,show a ≤ n-a by omega,show a+(n-a) = n by omega⟩,rfl⟩

lemma rep (A : Set ℕ) (h0 : 0 ∈ A) (n : ℕ) :
    r A n = ((Icc 1 (n / 2)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card +
      if n ∈ A then 1 else 0 := by
  have hh : Icc 0 (n / 2) = insert 0 (Icc 1 (n / 2)) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  rw [lower_count, hh, filter_insert]
  simp only [h0, Nat.sub_zero, true_and]
  split <;> simp

lemma split_mem {A : Set ℕ} (h0 : 0 ∈ A) {n : ℕ} (hn : n ∈ A) (hr : r A n ≠ 1) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ a < n ∧ b < n ∧ a+b=n := by
  rw [rep A h0, if_pos hn] at hr
  have hpos : 0 < ((Icc 1 (n / 2)).filter (fun a => a ∈ A ∧ n-a ∈ A)).card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp hpos
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp ha
  obtain ⟨hl,hh⟩ := mem_Icc.mp hl
  exact ⟨a,n-a,ha,hb,by omega,by omega,by omega⟩

lemma generate {A : Set ℕ} (h0 : 0 ∈ A) {n : ℕ} (hn : n ∈ A) :
    n ∈ AddSubmonoid.closure {q : ℕ | 0 < q ∧ r A q = 1} := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact zero_mem _
    by_cases h : r A n = 1
    · exact AddSubmonoid.subset_closure ⟨Nat.pos_of_ne_zero hz,h⟩
    obtain ⟨a,b,ha,hb,la,lb,e⟩ := split_mem h0 hn h
    rw [← e]
    exact add_mem (ih a la ha) (ih b lb hb)

lemma scale_eq (A : Set ℕ) {e : ℕ} (he : 0 < e) (j : ℕ)
    (divides : ∀ a ∈ A, ∀ b ∈ A, a+b=j*e → e ∣ a) :
    r {i : ℕ | i * e ∈ A} j = r A (j*e) := by
  rw [lower_count, lower_count]
  apply Finset.card_bij (fun a _ => a * e)
  · intro a ha
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp ha
    obtain ⟨_,hh⟩ := mem_Icc.mp hl
    have hu := Nat.mul_le_mul_right e (show a + a ≤ j by omega)
    rw [add_mul] at hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,show a*e ≤ j*e / 2 by omega⟩,ha,by rw [← Nat.sub_mul]; exact hb⟩
  · intro a _ b _ hab
    exact Nat.mul_right_cancel he hab
  · intro a ha
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp ha
    obtain ⟨_,hh⟩ := mem_Icc.mp hl
    obtain ⟨i,hi⟩ := divides a ha _ hb (by omega)
    rw [mul_comm] at hi
    subst a
    have hu : (i+i)*e ≤ j*e := by rw [add_mul]; omega
    have hh' := Nat.le_of_mul_le_mul_right hu he
    refine ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,ha,?_⟩,rfl⟩
    change (j-i) * e ∈ A
    rwa [Nat.sub_mul]

lemma shift_count (A : Set ℕ) (m : ℕ) (hm : ∀ a ∈ A, m ≤ a) (n : ℕ) :
    r {i : ℕ | i+m ∈ A} n = r A (n+2*m) := by
  unfold r
  refine Set.ncard_congr (fun p _ => (p.1+m,p.2+m)) ?_ ?_ ?_
  · rintro ⟨a,b⟩ ⟨ha,hb,hle,he⟩
    change a ≤ b at hle
    change a+b = n at he
    exact ⟨ha,hb,show a+m ≤ b+m by omega,show a+m+(b+m)=n+2*m by omega⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩ _ _ h
    change (a+m,b+m)=(x+m,y+m) at h
    simpa using h
  · rintro ⟨a,b⟩ ⟨ha,hb,hle,he⟩
    change a ≤ b at hle
    change a+b = n+2*m at he
    have la := hm a ha
    have lb := hm b hb
    have xa : a-m+m=a := by omega
    have xb : b-m+m=b := by omega
    refine ⟨(a-m,b-m),⟨?_,?_,show a-m ≤ b-m by omega,show a-m+(b-m)=n by omega⟩,?_⟩
    · change a-m+m ∈ A
      rwa [xa]
    · change b-m+m ∈ A
      rwa [xb]
    · exact Prod.ext xa xb

lemma normalize (A : Set ℕ) (hA : A.Infinite) (cap : ∀ n : ℕ, r A n ≤ 2)
    (exc : {n : ℕ | r A n = 1}.Finite) :
    ∃ B : Set ℕ, 0 ∈ B ∧ B.Infinite ∧ (∀ n : ℕ, r B n ≤ 2) ∧ {n : ℕ | r B n = 1}.Finite := by
  have hn : ∃ n : ℕ, n ∈ A := hA.nonempty
  let m := Nat.find hn
  have hm : m ∈ A := Nat.find_spec hn
  have hl : ∀ a ∈ A, m ≤ a := fun a ha => Nat.find_min' hn ha
  let B : Set ℕ := {i | i+m ∈ A}
  refine ⟨B,by simpa [B] using hm,?_,fun n => (shift_count A m hl n).le.trans (cap _),?_⟩
  · intro hfin
    obtain ⟨t,ht⟩ := hfin.bddAbove
    obtain ⟨a,ha,ha'⟩ := hA.exists_gt (t+m)
    have h : a-m ∈ B := by
      change a-m+m ∈ A
      rwa [Nat.sub_add_cancel (hl a ha)]
    have hb : a-m ≤ t := ht h
    omega
  · obtain ⟨t,ht⟩ := exc.bddAbove
    apply (Set.finite_Iic t).subset
    intro n hn
    have h : n+2*m ≤ t := ht ((shift_count A m hl n).symm.trans hn)
    exact show n ≤ t by omega

lemma generator_divides {A : Set ℕ} (h0 : 0 ∈ A)
    {d : ℕ} (hd : ∀ e : ℕ, 0 < e → r A e = 1 → d ∣ e)
    (n : ℕ) (hn : n ∈ A) : d ∣ n := by
  have h := generate h0 hn
  clear hn
  induction h using AddSubmonoid.closure_induction with
  | mem e he => exact hd e he.1 he.2
  | zero => exact dvd_zero d
  | add _ _ _ _ hx hy => exact dvd_add hx hy

lemma primitive (A : Set ℕ) (hA : A.Infinite) (cap : ∀ n : ℕ, r A n ≤ 2)
    (exc : {n : ℕ | r A n = 1}.Finite) :
    ∃ (B : Set ℕ) (E : Finset ℕ), 0 ∈ B ∧ B.Infinite ∧ (∀ n : ℕ, r B n ≤ 2) ∧
      (∀ n : ℕ, n ∈ E ↔ 0 < n ∧ r B n = 1) ∧
      (∀ d : ℕ, (∀ e ∈ E, d ∣ e) → d = 1) := by
  obtain ⟨C,hc,hi,hb,hs⟩ := normalize A hA cap exc
  let P (x : ℕ) := ∃ B : Set ℕ, 0 ∈ B ∧ B.Infinite ∧ (∀ n : ℕ, r B n ≤ 2) ∧
      {n : ℕ | r B n = 1}.Finite ∧ 0 < x ∧ x ∈ B
  have hex : ∃ x, P x := by
    obtain ⟨x,hx,hx'⟩ := hi.exists_gt 0
    exact ⟨x,C,hc,hi,hb,hs,hx',hx⟩
  let x := Nat.find hex
  obtain ⟨B,h0,hI,hcap,hsing,hx,hxB⟩ := (show P x from Nat.find_spec hex)
  have he : {n : ℕ | 0 < n ∧ r B n = 1}.Finite := hsing.subset (fun _ hn => hn.2)
  refine ⟨B,he.toFinset,h0,hI,hcap,fun n => he.mem_toFinset,?_⟩
  intro d hd
  have hdiv := generator_divides h0 (d := d) (fun n hn hr => hd n (he.mem_toFinset.mpr ⟨hn,hr⟩))
  obtain ⟨j,hj⟩ := hdiv x hxB
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (hdiv x hxB) hx
  have hjpos : 0 < j := by
    by_contra! h
    rw [show j=0 by omega,mul_zero] at hj
    omega
  let D : Set ℕ := {i | i*d ∈ B}
  have eq (n : ℕ) : r D n = r B (n*d) :=
    scale_eq B hdpos n (fun a ha _ _ _ => hdiv a ha)
  have hp : P j := by
    refine ⟨D,by simpa [D] using h0,?_,fun n => (eq n).le.trans (hcap _),?_,hjpos,?_⟩
    · intro hf
      obtain ⟨t,ht⟩ := hf.bddAbove
      obtain ⟨a,ha,ha'⟩ := hI.exists_gt (t*d)
      obtain ⟨b,hb'⟩ := hdiv a ha
      rw [mul_comm] at hb'
      have hbt : b ≤ t := ht (show b*d ∈ B from hb' ▸ ha)
      exact (not_lt_of_ge (hb' ▸ Nat.mul_le_mul_right d hbt : a ≤ t*d)) ha'
    · obtain ⟨t,ht⟩ := hsing.bddAbove
      apply (Set.finite_Iic t).subset
      intro n hn
      have hh : n*d ≤ t := ht ((eq n).symm.trans hn)
      exact (Nat.le_mul_of_pos_right n hdpos).trans hh
    · change j*d ∈ B
      rwa [mul_comm,← hj]
  have hmin : x ≤ j := Nat.find_min' hex hp
  have hle : d ≤ 1 := Nat.le_of_mul_le_mul_right (by rw [one_mul,← hj]; exact hmin) hjpos
  omega

lemma to_finset {B : Set ℕ} {E : Finset ℕ}
    (hE : ∀ n : ℕ, n ∈ E ↔ 0 < n ∧ r B n = 1)
    (hra : ∀ e : ℕ, 0 < e → r B e = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧
        k * e ∈ AddSubmonoid.closure {q : ℕ | 0 < q ∧ r B q = 1 ∧ q ≠ e}) :
    ∀ e ∈ E, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧ k * e ∈ AddSubmonoid.closure (↑(E.erase e) : Set ℕ) := by
  intro e he
  have heq : (↑(E.erase e) : Set ℕ) = {q : ℕ | 0 < q ∧ r B q = 1 ∧ q ≠ e} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_coe, mem_erase, hE]
    tauto
  rw [heq]
  exact hra e ((hE e).mp he).1 ((hE e).mp he).2

lemma many {B : Set ℕ} {E : Finset ℕ}
    (h0 : 0 ∈ B) (hi : B.Infinite) (cap : ∀ n : ℕ, r B n ≤ 2)
    (hE : ∀ n : ℕ, n ∈ E ↔ 0 < n ∧ r B n = 1)
    (prim : ∀ d : ℕ, (∀ e ∈ E, d ∣ e) → d = 1)
    (short : ∀ e ∈ E, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧
      k * e ∈ AddSubmonoid.closure (↑(E.erase e) : Set ℕ))
    (pairs : ∀ q p : ℕ, 1 ≤ q → q < p → p ≤ 9 → Nat.Coprime p q →
      ∀ A : Set ℕ, 0 ∈ A → (∀ n : ℕ, r A n ≤ 2) →
      (∀ i : ℕ, 0 < i → (r A i = 1 ↔ i = q ∨ i = p)) → A.Finite) :
    3 ≤ E.card := by
  have pos : ∀ e ∈ E, 0 < e := fun e he => ((hE e).mp he).1
  by_contra! h
  have hc : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
  rcases hc with h0c | h1c | h2c
  · have hh := prim 0 (by simp [card_eq_zero.mp h0c])
    omega
  · obtain ⟨e,he⟩ := card_eq_one.mp h1c
    have hm : e ∈ E := by simp [he]
    obtain ⟨k,hk,_,hr⟩ := short e hm
    simp only [he,erase_singleton,coe_empty,AddSubmonoid.closure_empty,AddSubmonoid.mem_bot] at hr
    exact (Nat.mul_pos hk (pos e hm)).ne' hr
  · obtain ⟨u,v,hne,he⟩ := card_eq_two.mp h2c
    obtain ⟨q,p,hl,hep⟩ : ∃ q p : ℕ, q < p ∧ E = {q,p} := by
      rcases lt_or_gt_of_ne hne with huv | hvu
      · exact ⟨u,v,huv,he⟩
      · exact ⟨v,u,hvu,he.trans (pair_comm _ _)⟩
    have hm : q ∈ E := by simp [hep]
    have hq := pos q hm
    have cop : Nat.Coprime p q := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      apply prim
      intro i hi'
      rw [hep,mem_insert,mem_singleton] at hi'
      rcases hi' with rfl | rfl
      · exact Nat.gcd_dvd_right _ _
      · exact Nat.gcd_dvd_left _ _
    obtain ⟨k,hk,hu,hr⟩ := short q hm
    have heq : E.erase q = {p} := by
      rw [hep,erase_insert (by simpa using hl.ne)]
    rw [heq,coe_singleton,AddSubmonoid.mem_closure_singleton] at hr
    obtain ⟨i,hii⟩ := hr
    rw [nsmul_eq_mul, Nat.cast_id] at hii
    have hd : p ∣ k*q := ⟨i,hii.symm.trans (mul_comm _ _)⟩
    have hp : p ≤ 9 := (Nat.le_of_dvd hk (cop.dvd_of_dvd_mul_right hd)).trans hu
    apply hi (pairs q p hq hl hp cop B h0 cap ?_)
    intro i hi'
    have hh := hE i
    simpa [hep,hi'] using hh.symm

lemma run_lower {A : Set ℕ} (h0 : 0 ∈ A) {s : Finset ℕ}
    (hs : ∀ a ∈ s, a ∈ A) (n : ℕ) :
    (s.filter (fun a => 1 ≤ a ∧ a ≤ n / 2 ∧ n-a ∈ s)).card + (if n ∈ s then 1 else 0) ≤ r A n := by
  rw [rep A h0]
  apply Nat.add_le_add
  · apply card_le_card
    intro a ha
    obtain ⟨ha,hl,hh,hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hh⟩,hs a ha,hs _ hb⟩
  · split
    · rename_i h; rw [if_pos (hs n h)]
    · exact Nat.zero_le _

lemma stalled {A : Set ℕ} (h0 : 0 ∈ A) (t : ℕ)
    (last : ∀ i, t < i → r A i ≠ 1)
    (gap : ∀ a ∈ A, a ≤ t → 2*a ≤ t) : A.Finite := by
  apply (Set.finite_Iic t).subset
  intro n hn
  change n ≤ t
  suffices 2*n ≤ t by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ t
    · exact gap n hn h
    obtain ⟨a,b,ha,hb,la,lb,e⟩ := split_mem h0 hn (last n (by omega))
    have ia := ih a la ha
    have ib := ih b lb hb
    omega

lemma identify {B : Set ℕ} {E : Finset ℕ}
    (h0 : 0 ∈ B) (cap : ∀ n : ℕ, r B n ≤ 2)
    (hE : ∀ n : ℕ, n ∈ E ↔ 0 < n ∧ r B n = 1)
    {t : ℕ} {s : Finset ℕ}
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ t)
    (bits : ∀ j : ℕ, 0 < j → j ≤ t → (j ∈ s ↔
      (s.filter (fun a => 1 ≤ a ∧ a ≤ j / 2 ∧ j-a ∈ s)).card % 2 =
        if j ∈ E then 0 else 1)) :
    ∀ j, j ∈ s ↔ 0 < j ∧ j ≤ t ∧ j ∈ B := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : 0 < j ∧ j ≤ t
    · obtain ⟨hl,hu⟩ := hj
      have hh : (Icc 1 (j / 2)).filter (fun a => a ∈ B ∧ j-a ∈ B) =
          s.filter (fun a => 1 ≤ a ∧ a ≤ j / 2 ∧ j-a ∈ s) := by
        ext a
        simp only [mem_filter,mem_Icc]
        by_cases ha : 1 ≤ a ∧ a ≤ j/2
        · rw [ih a (by omega), ih (j-a) (by omega)]
          simp only [ha.1,ha.2, show 0 < a by omega, show a ≤ t by omega,
            show 0 < j-a by omega,show j-a ≤ t by omega, true_and]
        · tauto
      have hc := rep B h0 j
      rw [hh] at hc
      have hb := cap j
      have hr : j ∈ E ↔ r B j = 1 := by rw [hE]; simp [hl]
      rw [bits j hl hu, and_iff_right hl, and_iff_right hu]
      by_cases he : j ∈ E
      · rw [if_pos he]
        have hr' := hr.mp he
        by_cases ha : j ∈ B <;> simp only [ha, if_true, if_false, iff_true, iff_false] at hc ⊢ <;> omega
      · rw [if_neg he]
        have hr' := mt hr.mpr he
        by_cases ha : j ∈ B <;> simp only [ha, if_true, if_false, iff_true, iff_false] at hc ⊢ <;> omega
    · exact iff_of_false (fun h => hj (hs j h)) (fun h => hj ⟨h.1,h.2.1⟩)

lemma exclude {B : Set ℕ} {E : Finset ℕ}
    (h0 : 0 ∈ B) (cap : ∀ n : ℕ, r B n ≤ 2)
    (hE : ∀ n : ℕ, n ∈ E ↔ 0 < n ∧ r B n = 1)
    {t : ℕ} {s : Finset ℕ}
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ t)
    (bits : ∀ j : ℕ, 0 < j → j ≤ t → (j ∈ s ↔
      (s.filter (fun a => 1 ≤ a ∧ a ≤ j / 2 ∧ j-a ∈ s)).card % 2 =
        if j ∈ E then 0 else 1))
    (endcase : (∃ n : ℕ, n ≤ 2*t ∧
        2 < (s.filter (fun a => 1 ≤ a ∧ a ≤ n / 2 ∧ n-a ∈ s)).card +
          (if n ∈ s then 1 else 0)) ∨
      ((∀ e ∈ E, e ≤ t) ∧ (∀ b ∈ s, 2*b ≤ t))) : B.Finite := by
  have heq := identify h0 cap hE hs bits
  rcases endcase with ⟨n,_,hn⟩ | ⟨lab,bd⟩
  · have hlo := run_lower h0 (s := s) (fun a ha => ((heq a).mp ha).2.2) n
    exact False.elim ((not_lt_of_ge (hlo.trans (cap n))) hn)
  · apply stalled h0 t
    · intro i hi hr
      exact hi.not_ge (lab i ((hE i).mpr ⟨by omega,hr⟩))
    · intro a ha hle
      by_cases hz : a = 0
      · omega
      exact bd a ((heq a).mpr ⟨by omega,hle,ha⟩)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set.main := by
  intro h1 h2 h3 A hA _ cap exc
  obtain ⟨B,E,h0,hi,hb,he,prim⟩ := primitive A hA cap exc
  have short := to_finset he (h1 B h0 hb)
  have size := many h0 hi hb he prim short h2
  obtain ⟨t,s,hs,bits,last⟩ := h3 E size (fun e h => ((he e).mp h).1) prim short
  exact hi (exclude h0 hb he hs bits last)

end
end OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1
