import OMAStatements.S_oeis_a121861

/-! At most k/2−1 different smaller even values can take the place of an
omitted even k on a prime opportunity. Count opportunities at stages ≥2,
where the two initial odd values have already been used. -/

namespace OMA.R_oeis_a121861_R1
open OMA.S_oeis_a121861

def H1 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, 0<k → 6 ∣ k →
  ∃ N, k/2 ≤ ((Finset.Icc 2 N).filter (fun n => (partialSum a n+k+1).Prime)).card

def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, 0<k → Even k → ¬ 3 ∣ k →
  ∃ N, k/2 ≤ ((Finset.Icc 2 N).filter (fun n =>
    (partialSum a n+1)%3 = k%3 ∧ (partialSum a n+k+1).Prime)).card

lemma extension (a : ℕ → ℕ) (n : ℕ) : ∃ m, eligible a n m := by
  let s := partialSum a n
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2*s+2)
  refine ⟨p-s-1,by omega,?_,?_⟩
  · intro h
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    have hle : a i ≤ s := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    omega
  · change (s+(p-s-1)+1).Prime
    rwa [show s+(p-s-1)+1=p by omega]

lemma greedy_exists : ∃ a : ℕ → ℕ, IsGreedy a := by
  classical
  let rows : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0) (fun n prev i =>
    if i=n+1 then Nat.find (extension prev n) else prev i)
  let a := fun n => rows n n
  have stable (n : ℕ) : ∀ i ≤ n, rows n i = a i := by
    induction n with
    | zero =>
      intro i hi
      have hi0 : i=0 := by omega
      rw [hi0]
    | succ n ih =>
      intro i hi
      by_cases h : i=n+1
      · subst i; rfl
      · change (if i=n+1 then _ else _) = _
        rw [if_neg h]
        exact ih i (by omega)
  refine ⟨a,?_⟩
  intro n
  have eq (m : ℕ) : eligible a n m ↔ eligible (rows n) n m := by
    have h (i : ℕ) (hi : i ∈ Finset.Icc 1 n) := (stable n i (Finset.mem_Icc.mp hi).2).symm
    have hs : partialSum a n = partialSum (rows n) n := Finset.sum_congr rfl h
    have hu : used a n = used (rows n) n := Finset.image_congr (fun _ hi => h _ hi)
    simp only [eligible,hs,hu]
  have ha : a (n+1)=Nat.find (extension (rows n) n) := by simp [a,rows]
  rw [ha]
  exact ⟨(eq _).mpr (Nat.find_spec _),fun m hm => Nat.find_min' _ ((eq m).mp hm)⟩

lemma sum_step (a : ℕ → ℕ) (n : ℕ) :
    partialSum a (n+1) = partialSum a n+a (n+1) :=
  Finset.sum_Icc_succ_top (by omega) a

lemma first_terms {a : ℕ → ℕ} (h : IsGreedy a) : a 1=1 ∧ a 2=3 := by
  have h1 := (h 0).2 1 (by norm_num [eligible,partialSum,used])
  have hp := (h 0).1.1
  change a 1 ≤ 1 at h1
  change 0 < a 1 at hp
  have e1 : a 1=1 := by omega
  have h2 := (h 1).2 3 (by norm_num [eligible,partialSum,used,e1])
  change a 2 ≤ 3 at h2
  have hu := (h 1).1
  simp [eligible,partialSum,used,e1] at hu
  have e2 : a 2=3 := by
    by_contra he
    have : a 2=2 := by omega
    norm_num [this] at hu
  exact ⟨e1,e2⟩

lemma even_after {a : ℕ → ℕ} (h : IsGreedy a) {n : ℕ} (hn : 2≤n) :
    Even (a (n+1)) := by
  obtain ⟨h1,h2⟩ := first_terms h
  have hsum : partialSum a 2 = 4 := by
    rw [show 2=1+1 by rfl,sum_step]; simp [partialSum,h1,h2]
  have parity (j : ℕ) (hj : 2≤j) : Even (partialSum a j) := by
    have bound : 4 ≤ partialSum a j := by
      rw [← hsum]
      apply Finset.sum_le_sum_of_subset
      exact Finset.Icc_subset_Icc_right hj
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    change j=i+1 at hi
    have prime := (h i).1.2.2
    rw [← sum_step,← hi] at prime
    obtain ⟨s,hs⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨s,by omega⟩
  obtain ⟨x,hx⟩ := parity n hn
  obtain ⟨y,hy⟩ := parity (n+1) (by omega)
  rw [sum_step] at hy
  exact ⟨y-x,by omega⟩

lemma no_repeat {a : ℕ → ℕ} (h : IsGreedy a) :
    Function.Injective (fun n => a (n+1)) := by
  have lt_ne {i j : ℕ} (hij : i<j) : a (i+1)≠a (j+1) := by
    intro eq
    exact (h j).1.2.1 (Finset.mem_image.mpr ⟨i+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,eq⟩)
  intro i j eq
  rcases lt_trichotomy i j with hij|hij|hij
  · exact False.elim (lt_ne hij eq)
  · exact hij
  · exact False.elim (lt_ne hij eq.symm)

lemma opportunity {a : ℕ → ℕ} (h : IsGreedy a) {k N : ℕ} (hk : 0<k)
    (hev : Even k) (hc : k/2 ≤ ((Finset.Icc 2 N).filter
      (fun n => (partialSum a n+k+1).Prime)).card) : ∃ j, 1≤j ∧ a j=k := by
  classical
  by_contra absent
  let S := (Finset.Icc 2 N).filter (fun n => (partialSum a n+k+1).Prime)
  have facts (n : ℕ) (hn : n ∈ S) : 0<a (n+1) ∧ a (n+1)<k ∧ Even (a (n+1)) := by
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    have hf : k ∉ used a n := by
      rintro hx
      obtain ⟨i,hi',he⟩ := Finset.mem_image.mp hx
      exact absent ⟨i,(Finset.mem_Icc.mp hi').1,he⟩
    have leq := (h n).2 k ⟨hk,hf,hp⟩
    have neq : a (n+1)≠k := fun eq => absent ⟨n+1,by omega,eq⟩
    exact ⟨(h n).1.1,lt_of_le_of_ne leq neq,even_after h (Finset.mem_Icc.mp hi).1⟩
  have card : S.card ≤ (Finset.Ico 1 (k/2)).card := by
    apply Finset.card_le_card_of_injOn (fun n => a (n+1)/2)
    · intro i hi
      obtain ⟨hp,hl,x,hx⟩ := facts i hi
      obtain ⟨z,hz⟩ := hev
      change a (i+1)/2 ∈ Finset.Ico 1 (k/2)
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    · intro i hi j hj eq
      obtain ⟨x,hx⟩ := (facts i hi).2.2
      obtain ⟨y,hy⟩ := (facts j hj).2.2
      apply no_repeat h
      change a (i+1)/2 = a (j+1)/2 at eq
      change a (i+1)=a (j+1)
      omega
  change k/2 ≤ S.card at hc
  rw [Nat.card_Ico] at card
  obtain ⟨z,hz⟩ := hev
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121861.main := by
  intro div3 other
  obtain ⟨a,h⟩ := greedy_exists
  obtain ⟨h1,h2⟩ := first_terms h
  refine ⟨a,h,fun k => ⟨?_,?_⟩⟩
  · rintro (rfl|rfl|⟨hev,hp⟩)
    · exact ⟨1,by omega,h1⟩
    · exact ⟨2,by omega,h2⟩
    · by_cases h3 : 3 ∣ k
      · obtain ⟨z,hz⟩ := hev
        have h6 : 6 ∣ k := by omega
        obtain ⟨N,hN⟩ := div3 a h k hp h6
        exact opportunity h hp ⟨z,hz⟩ hN
      · obtain ⟨N,hN⟩ := other a h k hp hev h3
        apply opportunity h hp hev (N := N)
        apply hN.trans (Finset.card_le_card ?_)
        intro i hi
        obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hi,hp.2⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rcases i with _|i
    · exact Or.inl h1
    rcases i with _|i
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨even_after h (by omega),(h _).1.1⟩)

end OMA.R_oeis_a121861_R1
