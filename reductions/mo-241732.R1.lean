import OMAStatements.S_mo_241732

namespace OMA.R_mo_241732_R1
open Finset OMA.S_mo_241732

-- Establish the bridge from the upstream list to a state with no history order.
lemma asSet (n : ℕ) :
    (terms n).toFinset = (Icc 1 (n+1)).image x := by
  induction n with
  | zero => simp [terms, x]
  | succ n ih =>
    have he : Icc 1 (n+1+1) = insert (n+1+1) (Icc 1 (n+1)) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [he, image_insert, ← ih]
    simp [x, terms]

lemma iterate_walk (t : ℕ) (ht : 1 ≤ t) (j : ℕ) :
    let F := fun a : Finset ℕ × ℕ =>
      let v := sInf {y : ℕ | 1 ≤ y ∧ y ∉ a.1 ∧ (y + a.2).Prime}
      (insert v a.1, v)
    F^[j] ((Icc 1 t).image x, x t) = ((Icc 1 (t+j)).image x, x (t+j)) := by
  intro F
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t+j ≠ 0 by omega)
    rw [hk, ← asSet, ← asSet]
    simp [x, F, terms]

lemma cancel (A B : Finset ℕ) (f : ℕ → ℤ)
    (eq : ∑ x ∈ A, f x = ∑ x ∈ B, f x) :
    ∑ x ∈ A \ B, f x = ∑ x ∈ B \ A, f x := by
  have h := sum_sdiff (f := f) (inter_subset_left (s₁ := A) (s₂ := B))
  have g := sum_sdiff (f := f) (inter_subset_right (s₁ := A) (s₂ := B))
  have ha : A \ (A ∩ B) = A \ B := by ext; simp
  have hb : B \ (A ∩ B) = B \ A := by ext; simp
  rw [ha] at h
  rw [hb] at g
  exact add_right_cancel (h.trans (eq.trans g.symm))

lemma three {A B : Finset ℕ} (card : A.card = B.card)
    (one : ∑ x ∈ A, (x : ℤ) = ∑ x ∈ B, (x : ℤ))
    (two : ∑ x ∈ A, (x : ℤ)^2 = ∑ x ∈ B, (x : ℤ)^2)
    (ne : A ≠ B) : 3 ≤ (A \ B).card := by
  have eq := card_sdiff_add_card_inter A B
  have eq' := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at eq'
  have h := cancel A B _ one
  have g := cancel A B _ two
  have apart : ∀ x ∈ A \ B, ∀ y ∈ B \ A, x ≠ y := by
    intro x hx y hy e
    subst y
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  by_contra! small
  have c : (A \ B).card = 0 ∨ (A \ B).card = 1 ∨ (A \ B).card = 2 := by omega
  rcases c with c|c|c
  · exact ne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp c)) card.ge)
  · obtain ⟨a,ha⟩ := card_eq_one.mp c
    obtain ⟨b,hb⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
    rw [ha,hb] at h apart
    simp at h
    exact apart a (by simp) b (by simp) h
  · obtain ⟨a,b,ab,ha⟩ := card_eq_two.mp c
    obtain ⟨u,v,uv,hb⟩ := card_eq_two.mp (show (B \ A).card = 2 by omega)
    rw [ha,hb] at h g apart
    simp only [sum_insert (show a ∉ ({b} : Finset ℕ) by simpa using ab),
      sum_insert (show u ∉ ({v} : Finset ℕ) by simpa using uv), sum_singleton] at h g
    have prod : 2 * ((a : ℤ) - u) * (a - v) = 0 := by
      linear_combination ((a : ℤ) - b - u - v) * h + g
    have au := apart a (by simp) u (by simp)
    have av := apart a (by simp) v (by simp)
    simp [sub_eq_zero, au, av] at prod

/-- Count equal sets from the moments alone. The window lemma also tests the current label. -/
lemma count (I : Finset ℕ) (A B : ℕ → Finset ℕ)
    (card : ∀ i ∈ I, (A i).card = (B i).card)
    (one : ∀ i ∈ I, ∑ x ∈ A i, (x : ℤ) = ∑ x ∈ B i, (x : ℤ))
    (two : ∀ i ∈ I, ∑ x ∈ A i, (x : ℤ)^2 = ∑ x ∈ B i, (x : ℤ)^2) :
    I.card ≤ (I.filter (fun i => A i = B i)).card + (∑ i ∈ I, (A i \ B i).card) / 3 := by
  have step : ∑ _i ∈ I, (3 : ℕ) ≤
      ∑ i ∈ I, (3 * (if A i = B i then 1 else 0) + (A i \ B i).card) := by
    apply sum_le_sum
    intro i hi
    split
    · omega
    · next h => simpa using three (card i hi) (one i hi) (two i hi) h
  rw [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, smul_eq_mul] at step
  omega

-- The greedy set of choices is nonempty for any finite starting state.
lemma grow (A : Finset ℕ × ℕ) (j : ℕ) :
    let F := fun a : Finset ℕ × ℕ =>
      let v := sInf {y : ℕ | 1 ≤ y ∧ y ∉ a.1 ∧ (y + a.2).Prime}
      (insert v a.1, v)
    (F^[j] A).1.card = A.1.card + j := by
  intro F
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let a := F^[j] A
    let P := {y : ℕ | 1 ≤ y ∧ y ∉ a.1 ∧ (y + a.2).Prime}
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (a.1.sup id + a.2 + 1)
    have hn : p - a.2 ∉ a.1 := by
      intro he
      have hl : p - a.2 ≤ a.1.sup id := Finset.le_sup (f := id) he
      omega
    have nonempty : P.Nonempty := by
      refine ⟨p - a.2, by omega, hn, ?_⟩
      rwa [Nat.sub_add_cancel (by omega : a.2 ≤ p)]
    have fresh : sInf P ∉ a.1 := (Nat.sInf_mem nonempty).2.1
    change (insert (sInf P) a.1).card = _
    rw [card_insert_of_notMem fresh]
    exact congrArg Nat.succ ih

-- Many restarts match the terminal label and the first two power sums.
def H1 : Prop :=
  ∀ b : ℕ, ∃ B : ℕ, b ≤ B ∧
    let X := B^14
    let h := B^10
    let L := Nat.log 2 X
    let K := X / (4*L^2)
    let F := fun a : Finset ℕ × ℕ =>
      let v := sInf {y : ℕ | 1 ≤ y ∧ y ∉ a.1 ∧ (y + a.2).Prime}
      (insert v a.1, v)
    let R := fun s : ℕ => F^[h] (Icc 1 s,s)
    let S := fun s : ℕ => (Icc 1 (s+h)).image x
    let I := (Ico X (3*X)).filter fun s =>
      Icc 1 s ⊆ S s ∧ (R s).2 = x (s+h) ∧
      (∑ y ∈ (R s).1, (y : ℤ)) = (∑ y ∈ S s, (y : ℤ)) ∧
      (∑ y ∈ (R s).1, (y : ℤ)^2) = (∑ y ∈ S s, (y : ℤ)^2)
    3*K < 2*I.card

-- On the same test, at most one extra label per candidate on average.
def H2 : Prop :=
  ∃ b : ℕ, ∀ B : ℕ, b ≤ B →
    let X := B^14
    let h := B^10
    let F := fun a : Finset ℕ × ℕ =>
      let v := sInf {y : ℕ | 1 ≤ y ∧ y ∉ a.1 ∧ (y + a.2).Prime}
      (insert v a.1, v)
    let R := fun s : ℕ => F^[h] (Icc 1 s,s)
    let S := fun s : ℕ => (Icc 1 (s+h)).image x
    let I := (Ico X (3*X)).filter fun s =>
      Icc 1 s ⊆ S s ∧ (R s).2 = x (s+h) ∧
      (∑ y ∈ (R s).1, (y : ℤ)) = (∑ y ∈ S s, (y : ℤ)) ∧
      (∑ y ∈ (R s).1, (y : ℤ)^2) = (∑ y ∈ S s, (y : ℤ)^2)
    (∑ s ∈ I, ((R s).1 \ S s).card) ≤ I.card

-- All but K translated walks hit an initial interval between ages h and 2h.
def H3 : Prop :=
  ∃ b : ℕ, ∀ B : ℕ, b ≤ B →
    let X := B^14
    let h := B^10
    let L := Nat.log 2 X
    let K := X / (4*L^2)
    let F := fun a : Finset ℕ × ℕ =>
      let v := sInf {y : ℕ | 1 ≤ y ∧ y ∉ a.1 ∧ (y + a.2).Prime}
      (insert v a.1, v)
    ∃ D : Finset ℕ, D.card ≤ K ∧
      ∀ s ∈ Ico X (3*X), s ∉ D →
        ∃ j ∈ Icc h (2*h), (F^[j] (Icc 1 s,s)).1 = Icc 1 (s+j)

-- This finite implication allows different budgets and arbitrary positive X.
lemma window (X h : ℕ) (hx : 1 ≤ X) (D : Finset ℕ) :
  let F := fun a : Finset ℕ × ℕ =>
    let v := sInf {y : ℕ | 1 ≤ y ∧ y ∉ a.1 ∧ (y + a.2).Prime}
    (insert v a.1, v)
  let R := fun s : ℕ => F^[h] (Icc 1 s,s)
  let S := fun s : ℕ => (Icc 1 (s+h)).image x
  let I := (Ico X (3*X)).filter fun s =>
    Icc 1 s ⊆ S s ∧ (R s).2 = x (s+h) ∧
    (∑ y ∈ (R s).1, (y : ℤ)) = (∑ y ∈ S s, (y : ℤ)) ∧
    (∑ y ∈ (R s).1, (y : ℤ)^2) = (∑ y ∈ S s, (y : ℤ)^2)
  (∑ s ∈ I, ((R s).1 \ S s).card) + 3*D.card < 3*I.card →
  (∀ s ∈ Ico X (3*X), s ∉ D →
    ∃ j ∈ Icc h (2*h), (F^[j] (Icc 1 s,s)).1 = Icc 1 (s+j)) →
  ∃ n ∈ Ico (X+h) (3*X+2*h), IsWabbity n := by
  intro F R S I margin good
  have start (s : ℕ) (hs : s ∈ I) : 1 ≤ s := by
    have lo : X ≤ s := (mem_Ico.mp (mem_filter.mp hs).1).1
    omega
  have sizes (s : ℕ) (hs : s ∈ I) : (R s).1.card = (S s).card := by
    have pos : 1 ≤ s+h := (start s hs).trans (Nat.le_add_right _ _)
    have orig : (F^[s+h-1] ((Icc 1 1).image x,x 1)).1.card =
        ((Icc 1 1).image x).card + (s+h-1) := grow _ _
    have orbit : F^[s+h-1] ((Icc 1 1).image x,x 1) =
        ((Icc 1 (1+(s+h-1))).image x,x (1+(s+h-1))) := iterate_walk 1 (by decide) _
    rw [orbit, Nat.add_sub_of_le pos] at orig
    have n : (S s).card = s+h := by
      simpa [S, Nat.add_sub_of_le pos] using orig
    have restart : (R s).1.card = (Icc 1 s).card + h := grow (Icc 1 s,s) h
    rw [restart, n]
    simp
  have budget := count I (fun s => (R s).1) S sizes
    (fun _ hs => (mem_filter.mp hs).2.2.2.1) (fun _ hs => (mem_filter.mp hs).2.2.2.2)
  let G := I.filter (fun s => (R s).1 = S s)
  have enough : D.card < G.card := by
    change I.card ≤ G.card + (∑ s ∈ I, ((R s).1 \ S s).card) / 3 at budget
    omega
  obtain ⟨s,hg,out⟩ := not_subset.mp (show ¬ G ⊆ D from fun sub =>
    (not_lt_of_ge (card_le_card sub)) enough)
  obtain ⟨hs,sets⟩ := mem_filter.mp hg
  obtain ⟨inside,_,last,_,_⟩ := mem_filter.mp hs
  have pos := start s hs
  have meet : F^[h] (Icc 1 s,s) = F^[h] ((Icc 1 s).image x,x s) := by
    rw [show F^[h] ((Icc 1 s).image x,x s) = (S s,x (s+h)) from iterate_walk s pos h]
    exact Prod.ext sets last
  obtain ⟨j,rangeJ,hit⟩ := good s inside out
  have hj : h ≤ j := (mem_Icc.mp rangeJ).1
  have shared : F^[j] (Icc 1 s,s) = F^[j] ((Icc 1 s).image x,x s) := by
    calc
      _ = F^[j-h] (F^[h] (Icc 1 s,s)) := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
      _ = _ := by rw [meet, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  change (F^[j] (Icc 1 s,s)).1 = Icc 1 (s+j) at hit
  rw [shared, show F^[j] ((Icc 1 s).image x,x s) = ((Icc 1 (s+j)).image x,x (s+j)) from
    iterate_walk s pos j] at hit
  obtain ⟨lo,hi⟩ := mem_Ico.mp inside
  have upper : j ≤ 2*h := (mem_Icc.mp rangeJ).2
  exact ⟨s+j, mem_Ico.mpr (by omega), by omega, hit⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_241732.main := by
  rintro h₁ ⟨b₂,h₂⟩ ⟨b₃,h₃⟩
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨B,hB,many⟩ := h₁ (m+b₂+b₃+2)
  have few := h₂ B (by omega)
  obtain ⟨D,small,good⟩ := h₃ B (by omega)
  let X := B^14
  let h := B^10
  let L := Nat.log 2 X
  let K := X / (4*L^2)
  let F := fun a : Finset ℕ × ℕ =>
    let v := sInf {y : ℕ | 1 ≤ y ∧ y ∉ a.1 ∧ (y + a.2).Prime}
    (insert v a.1, v)
  let R := fun s : ℕ => F^[h] (Icc 1 s,s)
  let S := fun s : ℕ => (Icc 1 (s+h)).image x
  let I := (Ico X (3*X)).filter fun s =>
    Icc 1 s ⊆ S s ∧ (R s).2 = x (s+h) ∧
    (∑ y ∈ (R s).1, (y : ℤ)) = (∑ y ∈ S s, (y : ℤ)) ∧
    (∑ y ∈ (R s).1, (y : ℤ)^2) = (∑ y ∈ S s, (y : ℤ)^2)
  change 3*K < 2*I.card at many
  change (∑ s ∈ I, ((R s).1 \ S s).card) ≤ I.card at few
  change D.card ≤ K at small
  have bx : B ≤ X := Nat.le_self_pow (by decide) B
  have margin : (∑ s ∈ I, ((R s).1 \ S s).card) + 3*D.card < 3*I.card := by omega
  obtain ⟨n,whereN,hit⟩ := window X h (by omega) D margin good
  have lo : X+h ≤ n := (mem_Ico.mp whereN).1
  exact ⟨n,hit,by omega⟩

end OMA.R_mo_241732_R1
