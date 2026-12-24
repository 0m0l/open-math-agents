import OMAStatements.S_mo_512887

namespace OMA.S_mo_512887

namespace Grig
noncomputable section
open Set
open scoped Classical

private abbrev Col := Set (Fin 2)
private abbrev V := Finset ℕ × Col

private theorem base_fin (g : Gen) (s : Finset ℕ) : (base g s).Finite := by
  have ht (k : ℕ) : (flipBit s k).Finite := by
    apply (s.finite_toSet.insert k).subset
    intro i hi
    simp only [flipBit, mem_ofPred_eq] at hi
    simp only [mem_insert_iff]
    tauto
  unfold base
  split
  · exact ht _
  split
  · exact ht _
  · exact s.finite_toSet

/-- The extra bits record the action on two kinds of nearby rays,
with the first zero at positions congruent to 0 and 1 modulo 3. -/
private def tint (g : Gen) (s : Set ℕ) (c : Col) : Col :=
  {i | ¬ (i ∈ c ↔ (¬ s.Nonempty ∧ active g i.val))}

private def move (g : Gen) (v : V) : V :=
  ⟨(base_fin g v.1).toFinset, tint g v.1 v.2⟩

private theorem move_val (g : Gen) (v : V) :
    ((move g v).1 : Set ℕ) = base g v.1 := by
  simp [move]

private theorem word_val (w : List Gen) (v : V) :
    ((act move w v).1 : Set ℕ) = act base w v.1 := by
  induction w generalizing v with
  | nil => rfl
  | cons g w ih =>
    change ((act move w (move g v)).1 : Set ℕ) = act base w (base g v.1)
    rw [ih, move_val]

private def testRay (s : Set ℕ) (c : Col) (p : ℕ) (i : Fin 2) : Set ℕ :=
  {k | k ∈ s ∨ k = p ∨ (k = p + 1 ∧ i ∈ c)}

private theorem first_zero {s : Set ℕ} {n : ℕ} (h : n ∈ s)
    (hl : ∀ k ∈ s, n ≤ k) : sInf s = n :=
  le_antisymm (Nat.sInf_le h) (hl _ (Nat.sInf_mem ⟨n,h⟩))

private theorem test_flip (s : Set ℕ) (c : Col) (p : ℕ) (i : Fin 2)
    (k : ℕ) (hk : k < p) :
    flipBit (testRay s c p i) k = testRay (flipBit s k) c p i := by
  ext j
  by_cases hj : j = k
  · subst j
    simp [testRay, flipBit, hk.ne, (show k ≠ p+1 by omega)]
  · simp [testRay, flipBit, hj]; tauto

private theorem test_step (g : Gen) (s : Set ℕ) (c : Col) (p : ℕ) (i : Fin 2)
    (hp : sInf s + 1 < p) (hi : p % 3 = i.val) :
    base g (testRay s c p i) = testRay (base g s) (tint g s c) p i := by
  have hr : (testRay s c p i).Nonempty := ⟨p, Or.inr (Or.inl rfl)⟩
  by_cases ha : g = .a
  · subst g
    have hc : tint .a s c = c := by ext; simp [tint, active]
    simp only [base, if_true, hc]
    exact test_flip _ _ _ _ _ (by omega)
  by_cases hs : s.Nonempty
  · have hm : sInf (testRay s c p i) = sInf s := by
      apply first_zero (Or.inl (Nat.sInf_mem hs) : sInf s ∈ testRay s c p i)
      intro k hk
      rcases hk with h | h | h
      · exact Nat.sInf_le h
      · omega
      · have := h.1
        omega
    have hc : tint g s c = c := by ext; simp [tint, hs]
    simp only [base, ha, if_false, hm, hs, hr, true_and, hc]
    split
    · exact test_flip _ _ _ _ _ hp
    · rfl
  · have hm : sInf (testRay s c p i) = p := by
      apply first_zero (Or.inr (Or.inl rfl) : p ∈ testRay s c p i)
      intro k hk
      rcases hk with h | h | h
      · exact (hs ⟨_,h⟩).elim
      · exact h.ge
      · have := h.1
        omega
    have ht : active g p ↔ active g i.val := by
      have hi' : i.val % 3 = i.val := Nat.mod_eq_of_lt (by omega)
      cases g <;> simp [active, hi, hi']
    have he : ∀ k, k ∉ s := fun k h => hs ⟨k,h⟩
    simp only [base, ha, if_false, hm, hs, hr, true_and, false_and, ht]
    ext k
    by_cases hk : k = p+1
    · subst k
      split <;> simp_all [flipBit, testRay, tint]
    · split <;> simp [flipBit, testRay, hk, he]

private theorem test_word (w : List Gen) (v : V) :
    ∃ N : ℕ, ∀ p > N, ∀ i : Fin 2, p % 3 = i.val →
      act base w (testRay v.1 v.2 p i) =
        testRay (act move w v).1 (act move w v).2 p i := by
  induction w generalizing v with
  | nil => exact ⟨0, fun _ _ _ _ => rfl⟩
  | cons g w ih =>
    obtain ⟨N,hN⟩ := ih (move g v)
    refine ⟨max N (sInf (v.1 : Set ℕ) + 1), ?_⟩
    intro p hp i hi
    change act base w (base g (testRay v.1 v.2 p i)) = _
    rw [test_step g _ _ _ _ (lt_of_le_of_lt (le_max_right ..) hp) hi]
    have hw := hN p (lt_of_le_of_lt (le_max_left ..) hp) i hi
    rw [move_val] at hw
    exact hw

private theorem rels (u w : List Gen) (h : act base u = act base w) :
    act move u = act move w := by
  funext v
  have hv : ((act move u v).1 : Set ℕ) = ((act move w v).1 : Set ℕ) := by
    rw [word_val, word_val, h]
  apply Prod.ext (Finset.coe_injective hv)
  ext i
  obtain ⟨M,hM⟩ := test_word u v
  obtain ⟨N,hN⟩ := test_word w v
  obtain ⟨B,hB⟩ := (act move w v).1.finite_toSet.bddAbove
  let p := 3 * (M + N + B + 1) + i.val
  have hi : p % 3 = i.val := by unfold p; omega
  have h₁ := hM p (by unfold p; omega) i hi
  have h₂ := hN p (by unfold p; omega) i hi
  rw [h, h₂, hv] at h₁
  have hb : p+1 ∉ ((act move w v).1 : Set ℕ) := by
    intro he
    have : p+1 ≤ B := hB he
    unfold p at this
    omega
  have := Set.ext_iff.mp h₁.symm (p+1)
  simpa only [testRay, mem_ofPred_eq, hb, false_or, Nat.succ_ne_self, eq_self_iff_true,
    true_and] using this

private def Joined (x y : V) : Prop :=
  (∃ u, act move u x = y) ∧ (∃ v, act move v y = x)

private theorem Joined.symm {x y : V} (h : Joined x y) : Joined y x := ⟨h.2,h.1⟩

private theorem Joined.trans {x y z : V} (h : Joined x y) (k : Joined y z) : Joined x z := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := k
  constructor
  · refine ⟨u ++ a, ?_⟩
    unfold act at *
    rw [List.foldl_append, hu, ha]
  · refine ⟨b ++ v, ?_⟩
    unfold act at *
    rw [List.foldl_append, hb, hv]

private theorem joined_step (g : Gen) (x y : V)
    (h : base g x.1 = y.1) (k : base g y.1 = x.1)
    (h' : tint g x.1 x.2 = y.2) (k' : tint g y.1 y.2 = x.2) :
    Joined x y := by
  constructor
  · refine ⟨[g], show move g x = y from Prod.ext ?_ h'⟩
    exact Finset.coe_injective ((move_val g x).trans h)
  · refine ⟨[g], show move g y = x from Prod.ext ?_ k'⟩
    exact Finset.coe_injective ((move_val g y).trans k)

private theorem flip_insert (s : Finset ℕ) (n : ℕ) (hn : n ∉ s) :
    flipBit s n = (↑(insert n s) : Set ℕ) ∧ flipBit (↑(insert n s)) n = ↑s := by
  constructor <;> ext k <;> by_cases hk : k = n <;> simp [flipBit,hk,hn]

private theorem join_next (n : ℕ) (s : Finset ℕ) (c : Col) (hs : ∀ k ∈ s, n + 1 < k) :
    Joined (insert n s,c) (insert (n+1) (insert n s),c) := by
  obtain ⟨g,ha,hg⟩ : ∃ g : Gen, g ≠ .a ∧ active g n := by
    by_cases h : n % 3 = 2
    · exact ⟨.c, by decide, show n % 3 ≠ 1 by omega⟩
    · exact ⟨.b, by decide, h⟩
  let t := insert n s
  let u := insert (n+1) t
  have ht : (t : Set ℕ).Nonempty := ⟨n, by simp [t]⟩
  have hu : (u : Set ℕ).Nonempty := ⟨n, by simp [u,t]⟩
  have mt : sInf (t : Set ℕ) = n := by
    apply first_zero (show n ∈ (t : Set ℕ) by simp [t])
    intro k hk
    simp only [t, Finset.mem_coe, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact le_rfl
    · exact le_trans (Nat.le_succ _) (hs k hk).le
  have mu : sInf (u : Set ℕ) = n := by
    apply first_zero (show n ∈ (u : Set ℕ) by simp [u,t])
    intro k hk
    simp only [u, Finset.mem_coe, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact Nat.le_succ _
    · rw [← mt]
      exact Nat.sInf_le hk
  have hn : n+1 ∉ s := fun h => (lt_irrefl _) (hs _ h)
  obtain ⟨h,k⟩ := flip_insert t (n+1) (by simp [t, hn])
  change Joined (t,c) (u,c)
  apply joined_step g
  · simpa only [base, ha, if_false, mt, ht, hg, and_self, if_true] using h
  · simpa only [base, ha, if_false, mu, hu, hg, and_self, if_true] using k
  · ext; simp [tint,ht]
  · ext; simp [tint,hu]

private theorem join_insert (n : ℕ) (s : Finset ℕ) (c : Col) (hs : ∀ k ∈ s, n < k) :
    Joined (s,c) (insert n s,c) := by
  induction n generalizing s with
  | zero =>
    have hn : 0 ∉ s := fun h => (lt_irrefl _) (hs _ h)
    obtain ⟨h,k⟩ := flip_insert s 0 hn
    apply joined_step .a
    · simpa only [base, if_true] using h
    · simpa only [base, if_true] using k
    · ext; simp [tint,active]
    · ext; simp [tint,active]
  | succ n ih =>
    have h₁ := ih s (fun k hk => Nat.lt_of_succ_lt (hs k hk))
    have h₂ := ih (insert (n+1) s) (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Nat.lt_succ_self _
      · exact Nat.lt_of_succ_lt (hs k hk))
    rw [Finset.insert_comm] at h₂
    exact (h₁.trans (join_next n s c hs)).trans h₂.symm

private theorem join_sheet (s : Finset ℕ) (c : Col) : Joined (∅,c) (s,c) := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
  | insert a s hs ih => exact ih.trans (join_insert a s c hs)

private theorem join_colors (c : Col) : Joined (∅,∅) (∅,c) := by
  by_cases hc : c = ∅
  · subst c; exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
  obtain ⟨g,ha,hg⟩ : ∃ g : Gen, g ≠ .a ∧ ∀ i : Fin 2, i ∈ c ↔ active g i.val := by
    by_cases h : (0 : Fin 2) ∈ c
    · by_cases k : (1 : Fin 2) ∈ c
      · exact ⟨.b, by decide, by intro i; fin_cases i <;> simp [active, h, k]⟩
      · exact ⟨.c, by decide, by intro i; fin_cases i <;> simp [active, h, k]⟩
    · by_cases k : (1 : Fin 2) ∈ c
      · exact ⟨.d, by decide, by intro i; fin_cases i <;> simp [active, h, k]⟩
      · have he : c = ∅ := by ext i; fin_cases i <;> simp [h,k]
        exact (hc he).elim
  apply joined_step g
  · simp [base, ha]
  · simp [base, ha]
  · ext i; simp [tint, hg]
  · ext i; simp [tint, hg]

private theorem transitive (x y : V) : ∃ w, act move w x = y := by
  have hj (v : V) : Joined (∅,∅) v := (join_colors v.2).trans (join_sheet v.1 v.2)
  exact ((hj x).symm.trans (hj y)).1

private def colour (i : Fin 3) : Col := {j | j.val = i.val}

theorem example_exists : ∃ (X : Type) (f : Gen → X → X), Valid f ∧
    ∃ s : Fin 3 → Set X, (∀ i, (s i).Infinite) ∧
      (∀ i, ∀ g, {x | ¬ (x ∈ s i ↔ f g x ∈ s i)}.Finite) ∧
      Pairwise (fun i j => Disjoint (s i) (s j)) := by
  refine ⟨V, move, ⟨rels, transitive⟩, fun i => {v | v.2 = colour i}, ?_, ?_, ?_⟩
  · intro i
    have hi : Function.Injective (fun n : ℕ => (({n} : Finset ℕ),colour i)) := by
      intro n m h
      simpa using h
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    rfl
  · intro i g
    apply (Set.finite_range (fun c : Col => ((∅ : Finset ℕ),c))).subset
    rintro ⟨s,c⟩ hx
    by_cases hs : (s : Set ℕ).Nonempty
    · have hc : tint g s c = c := by ext; simp [tint, hs]
      exact (hx (show c = colour i ↔ tint g s c = colour i by rw [hc])).elim
    · have he : s = ∅ := Finset.coe_injective (by simpa using Set.not_nonempty_iff_eq_empty.mp hs)
      subst s
      exact ⟨c,rfl⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro v hi hj
    have hc : colour i = colour j := Eq.trans (Eq.symm hi) hj
    have hm := Set.ext_iff.mp hc
    have h₀ := hm 0
    have h₁ := hm 1
    simp [colour] at h₀ h₁
    omega

end
end Grig
open Filter Set
open scoped Classical

private theorem endEmbed {X I : Type} (B : Set X → Prop) (s : I → Set X)
    (hi : ∀ i, (s i).Infinite) (hb : ∀ i, B (s i))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    ∃ f : I ↪ Ends B, ∀ i, (f i).val ⟨s i,hb i⟩ := by
  have hex (i : I) : ∃ e : Ends B, e.val ⟨s i,hb i⟩ := by
    have := (hi i).cofinite_inf_principal_neBot
    obtain ⟨u, hu⟩ := Ultrafilter.exists_le (cofinite ⊓ 𝓟 (s i))
    exact ⟨⟨fun t => t.val ∈ u, u, hu.trans inf_le_left, fun _ => Iff.rfl⟩,
      (hu.trans inf_le_right) (show s i ∈ 𝓟 (s i) from Subset.rfl)⟩
  choose f hf using hex
  refine ⟨⟨f, ?_⟩, hf⟩
  intro i j hij
  by_contra hn
  obtain ⟨u,_,hu⟩ := (f i).property
  have hj := hf j
  rw [← hij] at hj
  have hm : s i ∩ s j ∈ (u : Filter X) :=
    inter_mem ((hu _).mp (hf i)) ((hu _).mp hj)
  exact (Filter.nonempty_of_mem hm).ne_empty (Set.disjoint_iff_inter_eq_empty.mp (hd hn))

private theorem grigNo : ¬ Grig.Few := by
  obtain ⟨X,f,hf,s,hi,hb,hd⟩ := Grig.example_exists
  intro h
  exact h X f hf ⟨(endEmbed _ s hi hb hd).choose⟩

namespace Lamp
private abbrev X := ℤ × Bool × Bool
private abbrev D := (Bool × Bool) ⊕ Bool
private def shift (j : ℤ) (x : X) : X := (x.1+j,x.2)
private def lamp (i : ℤ) (x : X) : X :=
  if x.1+i < 0 then (x.1,!x.2.1,x.2.2)
  else if x.1+i = 0 then (x.1,x.2.1,!x.2.2) else x

private theorem validEx : Valid shift lamp := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x; simp [shift]
  · intro i j x; simp [shift, add_assoc]
  · rintro i ⟨n,a,b⟩
    simp only [lamp]; split_ifs <;> simp_all
  · rintro i j ⟨n,a,b⟩
    by_cases h : n+i < 0 <;> by_cases k : n+i = 0 <;>
      by_cases l : n+j < 0 <;> by_cases m : n+j = 0 <;> simp [lamp,h,k,l,m]
  · rintro i j ⟨n,a,b⟩
    simp [lamp,shift,add_assoc]; split_ifs <;> rfl
  · rintro ⟨n,a,b⟩ ⟨m,c,d⟩
    have hn : n + (-n-1) < 0 := by omega
    by_cases h : a = c <;> by_cases k : b = d
    · exact ⟨[], m-n, by simp [shift,h,k]⟩
    · have hd : (!b) = d := by cases b <;> cases d <;> simp_all
      exact ⟨[-n], m-n, by simp [shift,lamp,h,hd]⟩
    · have hc : (!a) = c := by cases a <;> cases c <;> simp_all
      exact ⟨[-n-1], m-n, by simp [shift,lamp,hn,hc,k]⟩
    · have hc : (!a) = c := by cases a <;> cases c <;> simp_all
      have hd : (!b) = d := by cases b <;> cases d <;> simp_all
      exact ⟨[-n-1,-n], m-n, by simp [shift,lamp,hn,hc,hd]⟩

private def label (x : X) : D :=
  if x.1 < 0 then .inr x.2.2 else .inl x.2

private def block (d : D) : Set X := {x | label x = d}

private theorem infBlock (d : D) : (block d).Infinite := by
  cases d with
  | inl p =>
    apply (Set.infinite_range_of_injective (f := fun n : ℕ => ((n : ℤ),p))
      (by intro i j h; simpa using h)).mono
    rintro _ ⟨n,rfl⟩; simp [block,label]
  | inr b =>
    apply (Set.infinite_range_of_injective (f := fun n : ℕ => (-(n : ℤ)-1,false,b))
      (by intro i j h; simp at h; omega)).mono
    rintro _ ⟨n,rfl⟩; simp [block,label,show -(n : ℤ)-1 < 0 by omega]

private theorem cutBlock (d : D) : Cuts shift lamp (block d) := by
  constructor
  · apply (Set.finite_range (fun p : Bool × Bool => ((-1 : ℤ),p))).subset
    rintro ⟨n,p⟩ h
    by_cases hn : n = -1
    · exact ⟨p,by rw [hn]⟩
    exact (h (by simp [block,label,shift,show n+1 < 0 ↔ n < 0 by omega])).elim
  · apply (Set.finite_range (fun p : Bool × Bool => ((0 : ℤ),p))).subset
    rintro ⟨n,a,b⟩ h
    by_cases hn : n = 0
    · exact ⟨(a,b),by rw [hn]⟩
    by_cases hk : n < 0 <;> exact (h (by simp [block,label,lamp,hk,hn])).elim

/-- A finite-boundary set eventually takes a single truth value on
each of the four right rays and each of the two left ladders. -/
private theorem stable (s : Subtype (Cuts shift lamp)) (d : D) :
    ∃ p : Prop, ∀ᶠ x in cofinite, x ∈ block d → (x ∈ s.val ↔ p) := by
  let bad := {x | ¬ (x ∈ s.val ↔ shift 1 x ∈ s.val)} ∪
    {x | ¬ (x ∈ s.val ↔ lamp 0 x ∈ s.val)}
  have hf : bad.Finite := s.property.1.union s.property.2
  obtain ⟨M,hM⟩ := (hf.image (fun x => |x.1|)).bddAbove
  let N := |M| + 1
  have hn : 0 < N := by unfold N; have := abs_nonneg M; omega
  have good (n : ℤ) (p : Bool × Bool) (h : N ≤ |n|) : (n,p) ∉ bad := by
    intro hh
    have h' : |n| ≤ M := hM ⟨(n,p),hh,rfl⟩
    unfold N at h; have := le_abs_self M; omega
  have step (n : ℤ) (p : Bool × Bool) (h : N ≤ |n|) :
      (n,p) ∈ s.val ↔ (n+1,p) ∈ s.val := by
    by_contra he
    exact good n p h (Or.inl he)
  have right (k : ℕ) (p : Bool × Bool) :
      (N+k,p) ∈ s.val ↔ (N,p) ∈ s.val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (step _ p (le_trans (by omega) (le_abs_self _))).symm.trans ih
  have left (k : ℕ) (p : Bool × Bool) :
      (-N-k,p) ∈ s.val ↔ (-N,p) ∈ s.val := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step (-N-↑(k+1)) p (le_trans (by omega) (neg_le_abs _))
      rw [show -N-↑(k+1 : ℕ)+1 = -N-k by omega] at h
      exact h.trans ih
  let ref : D → X := Sum.elim (fun p => (N,p)) (fun b => (-N,false,b))
  refine ⟨ref d ∈ s.val, ?_⟩
  have small := (Set.finite_Icc (-N) N).prod (Set.finite_univ (α := Bool × Bool))
  filter_upwards [small.eventually_cofinite_notMem] with x hx
  rcases x with ⟨n,a,b⟩
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true] at hx
  intro he
  change label (n,a,b) = d at he
  subst d
  by_cases hl : n < 0
  · simp only [label,hl,if_true,ref,Sum.elim_inr]
    have h := left (-N-n).toNat (a,b)
    rw [show -N - ((-N-n).toNat : ℤ) = n by omega] at h
    apply h.trans
    cases a
    · rfl
    · have he : (-N,true,b) ∈ s.val ↔ lamp 0 (-N,true,b) ∈ s.val := by
        by_contra hh
        exact good (-N) (true,b) (by rw [abs_neg]; exact le_abs_self _) (Or.inr hh)
      simpa [lamp,hn] using he
  · simp only [label,hl,if_false,ref,Sum.elim_inl]
    have h := right (n-N).toNat (a,b)
    rw [show N + ((n-N).toNat : ℤ) = n by omega] at h
    exact h

private theorem six : Nonempty (D ≃ Ends (Cuts shift lamp)) := by
  have hd : Pairwise (fun i j => Disjoint (block i) (block j)) := by
    intro i j hn
    exact Set.disjoint_left.mpr fun x h k => hn (Eq.trans (Eq.symm h) k)
  obtain ⟨f,hf⟩ := endEmbed _ block infBlock cutBlock hd
  refine ⟨Equiv.ofBijective f ⟨f.injective, ?_⟩⟩
  intro e
  obtain ⟨u,hu,eu⟩ := e.property
  have h : ∀ᶠ x in (u : Filter X), ∃ d, x ∈ block d :=
    Eventually.of_forall fun x => ⟨label x,rfl⟩
  obtain ⟨d,hd'⟩ := u.eventually_exists_iff.mp h
  obtain ⟨v,hv,ev⟩ := (f d).property
  have hdv : ∀ᶠ x in (v : Filter X), x ∈ block d :=
    (ev ⟨block d,cutBlock d⟩).mp (hf d)
  refine ⟨d, Subtype.ext ?_⟩
  funext s
  obtain ⟨p,hp⟩ := stable s d
  have value (w : Ultrafilter X) (hw : (w : Filter X) ≤ cofinite)
      (hdw : ∀ᶠ x in (w : Filter X), x ∈ block d) : s.val ∈ w ↔ p := by
    have hh := (hp.filter_mono hw).and hdw
    constructor
    · intro hm
      obtain ⟨x,⟨ha,hb⟩,hc⟩ := (hh.and (show ∀ᶠ x in (w : Filter X), x ∈ s.val from hm)).exists
      exact (ha hb).mp hc
    · intro hpp
      exact hh.mono fun x hx => (hx.1 hx.2).mpr hpp
  exact propext (((ev s).trans (value v hv hdv)).trans ((eu s).trans (value u hu hd')).symm)

theorem lampNo : ¬ Few := by
  intro h
  obtain ⟨e⟩ := six
  have : Finite (Ends (Cuts shift lamp)) := Finite.of_equiv D e
  have hc : Nat.card (Ends (Cuts shift lamp)) = 6 := by
    rw [← Nat.card_congr e]
    simp [D,Nat.card_eq_fintype_card]
  rcases h X shift lamp validEx with ⟨_,hi⟩ | ⟨_,hz | ⟨n,hn⟩⟩
  · exact hi.false
  · omega
  · by_cases h3 : 3 ≤ n
    · have h8 : 2^3 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) h3
      omega
    · interval_cases n <;> norm_num [hc] at hn

end Lamp

/-- The root value and the finite sets of crossing edges for a finite
monoid generating set determine a cut on the whole orbit. -/
theorem countCuts {G : Type} [Group G] [Group.FG G] (a : Action G) :
    Countable (Subtype a.cut) := by
  classical
  obtain ⟨S, hS, hf⟩ := (Monoid.fg_iff (M := G)).mp inferInstance
  let : Finite S := hf
  have gen (g : G) : g ∈ Submonoid.closure S := by rw [hS]; exact Submonoid.mem_top g
  let word : List S → G := fun l => (l.map Subtype.val).prod
  have onto : Function.Surjective word := by
    intro g
    refine Submonoid.closure_induction (motive := fun y _ => ∃ l, word l = y)
      ?_ ⟨[], rfl⟩ ?_ (gen g)
    · intro y hy
      exact ⟨[⟨y,hy⟩], by simp [word]⟩
    · rintro x y _ _ ⟨l,rfl⟩ ⟨k,rfl⟩
      exact ⟨l ++ k, by simp [word]⟩
  let : Countable G := onto.countable
  have orbit : Function.Surjective (fun g => a.move g a.point) := a.trans a.point
  let : Countable a.X := orbit.countable
  let code : Subtype a.cut → Prop × (S → Finset a.X) :=
    fun s => (a.point ∈ s.val, fun i => (s.property i.val).toFinset)
  refine Function.Injective.countable (f := code) ?_
  intro s t h
  have root : a.point ∈ s.val ↔ a.point ∈ t.val := Iff.of_eq (congrArg Prod.fst h)
  have step (g : G) (hg : g ∈ S) (x : a.X) (hx : x ∈ s.val ↔ x ∈ t.val) :
      a.move g x ∈ s.val ↔ a.move g x ∈ t.val := by
    have he : (s.property g).toFinset = (t.property g).toFinset :=
      congrFun (congrArg Prod.snd h) ⟨g,hg⟩
    have hm : x ∈ (s.property g).toFinset ↔ x ∈ (t.property g).toFinset := by rw [he]
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hm
    change (¬ (x ∈ s.val ↔ a.move g x ∈ s.val)) ↔
      (¬ (x ∈ t.val ↔ a.move g x ∈ t.val)) at hm
    tauto
  apply Subtype.ext
  ext y
  obtain ⟨g,rfl⟩ := a.trans a.point y
  refine Submonoid.closure_induction (motive := fun k _ => ∀ x : a.X,
    (x ∈ s.val ↔ x ∈ t.val) → (a.move k x ∈ s.val ↔ a.move k x ∈ t.val))
    step ?_ ?_ (gen g) a.point root
  · intro x hx
    rwa [a.unit]
  · intro i j _ _ hi hj x hx
    rw [a.mul]
    exact hj _ (hi x hx)


private theorem evaluateCut {X : Type} {B : Set X → Prop} (s t : Subtype B) :
    (∀ e : Ends B, e.val s ↔ e.val t) ↔
      (∀ᶠ x in cofinite, x ∈ s.val ↔ x ∈ t.val) := by
  constructor
  · intro h
    change {x | x ∈ s.val ↔ x ∈ t.val} ∈ (cofinite : Filter X)
    apply Filter.mem_iff_ultrafilter.mpr
    intro u hu
    have he : s.val ∈ u ↔ t.val ∈ u :=
      h ⟨fun r => r.val ∈ u, u, hu, fun _ => Iff.rfl⟩
    change ∀ᶠ x in (u : Filter X), x ∈ s.val ↔ x ∈ t.val
    rcases u.mem_or_compl_mem s.val with hs | hs
    · have ht := he.mp hs
      filter_upwards [show s.val ∈ (u : Filter X) from hs,
        show t.val ∈ (u : Filter X) from ht] with x hx hy
      exact iff_of_true hx hy
    · have ht : t.valᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.mpr
        (mt he.mpr (Ultrafilter.compl_mem_iff_notMem.mp hs))
      filter_upwards [show s.valᶜ ∈ (u : Filter X) from hs,
        show t.valᶜ ∈ (u : Filter X) from ht] with x hx hy
      exact iff_of_false hx hy
  · intro h e
    obtain ⟨u,hu,eu⟩ := e.property
    exact (eu s).trans ((Filter.eventually_congr (h.filter_mono hu)).trans (eu t).symm)

theorem finiteLaw : FiniteLaw := by
  intro G inst a
  constructor
  · intro h
    let f : Subtype a.cut → Ends a.cut → Prop := fun s e => e.val s
    have hf : (f '' Set.univ).Finite := Set.toFinite _
    obtain ⟨F,_,hF,hEq⟩ := hf.exists_subset_finite_image_eq
      (f := f) (s := Set.univ) (by exact le_rfl)
    refine ⟨F,hF,fun s => ?_⟩
    have hs : f s ∈ f '' F := by
      rw [hEq]
      exact ⟨s, Set.mem_univ _, rfl⟩
    obtain ⟨t,ht,he⟩ := hs
    exact ⟨t,ht,(evaluateCut s t).mp (fun e => Iff.of_eq (congrFun he.symm e))⟩
  · rintro ⟨F,hF,h⟩
    let : Finite F := hF.to_subtype
    refine Finite.of_injective (fun e : Ends a.cut => fun t : F => e.val t.val) ?_
    intro e d hed
    apply Subtype.ext
    funext s
    obtain ⟨t,ht,hst⟩ := h s
    have k := (evaluateCut s t).mpr hst
    exact propext ((k e).trans ((Iff.of_eq (congrFun hed ⟨t,ht⟩)).trans (k d).symm))


private theorem finiteOrbitZero {X : Type} [Finite X] (B : Set X → Prop) :
    Cardinal.mk (Ends B) = 0 := by
  refine Cardinal.mk_eq_zero_iff.mpr ⟨fun e => ?_⟩
  obtain ⟨u,hu,_⟩ := e.property
  have hz : (∅ : Set X) ∈ (u : Filter X) :=
    hu (by rw [Filter.cofinite_eq_bot]; simp)
  exact (Filter.nonempty_of_mem hz).ne_empty rfl

theorem spectrumLaw : SpectrumLaw := by
  intro G instG
  let t : Action G := {
    X := Unit
    point := ()
    move := fun _ x => x
    unit := fun _ => rfl
    mul := fun _ _ _ => rfl
    trans := fun _ _ => ⟨1, Subsingleton.elim _ _⟩ }
  have hz : 0 ∈ Spectrum G := ⟨t, @finiteOrbitZero Unit _ t.cut⟩
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro hG
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hz)
    rintro κ ⟨a,rfl⟩
    have : Finite a.X :=
      Finite.of_surjective (fun g : G => a.move g a.point) (a.trans a.point)
    exact finiteOrbitZero a.cut
  · intro hG
    let a : Action G := {
      X := G
      point := 1
      move := fun g x => x * g
      unit := mul_one
      mul := fun g h x => (mul_assoc x g h).symm
      trans := fun x y => ⟨x⁻¹ * y, by simp⟩ }
    obtain ⟨u,hu⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter G)
    refine ⟨Cardinal.mk (Ends a.cut), ⟨a,rfl⟩, Cardinal.mk_ne_zero_iff.mpr ?_⟩
    exact ⟨⟨fun s => s.val ∈ u, u, hu, fun _ => Iff.rfl⟩⟩
  · rintro H instH π hπ κ ⟨a,rfl⟩
    let b : Action G := {
      X := a.X
      point := a.point
      move := fun g x => a.move (π g) x
      unit := fun x => by rw [map_one]; exact a.unit x
      mul := fun g h x => by rw [map_mul]; exact a.mul _ _ _
      trans := by
        intro x y
        obtain ⟨h,hh⟩ := a.trans x y
        obtain ⟨g,rfl⟩ := hπ h
        exact ⟨g,hh⟩ }
    have he : b.cut = a.cut := by
      funext s
      apply propext
      constructor
      · intro hs h
        obtain ⟨g,rfl⟩ := hπ h
        exact hs g
      · exact fun hs g => hs (π g)
    exact ⟨b, congrArg (fun B : Set a.X → Prop => Cardinal.mk (Ends B)) he⟩


section
variable {G : Type} [Group G] (a : Action G)
private def region (s : Subtype a.cut) : Set (Ends a.cut) := {e | e.val s}

private def meetCut (s t : Subtype a.cut) : Subtype a.cut :=
  ⟨s.val ∩ t.val, by
    intro g
    apply ((s.property g).union (t.property g)).subset
    intro x hx
    simp only [mem_union, mem_ofPred_eq, mem_inter_iff] at *
    tauto⟩

private def negCut (s : Subtype a.cut) : Subtype a.cut :=
  ⟨s.valᶜ, by
    intro g
    apply (s.property g).subset
    exact fun _ h k => h (not_congr k)⟩

private theorem regionMeet (s t : Subtype a.cut) (e : Ends a.cut) :
    e ∈ region a (meetCut a s t) ↔ e.val s ∧ e.val t := by
  obtain ⟨u,_,h⟩ := e.property
  change e.val _ ↔ _
  rw [h, h, h]
  exact Filter.inter_mem_iff

private theorem regionNeg (s : Subtype a.cut) (e : Ends a.cut) :
    e.val (negCut a s) ↔ ¬ e.val s := by
  obtain ⟨u,_,h⟩ := e.property
  rw [h, h]
  exact Ultrafilter.compl_mem_iff_notMem

private theorem bigSplit [Group.FG G] (hn : ¬ Countable (Ends a.cut)) : Splits a := by
  let := countCuts a
  let F := {s : Subtype a.cut | ¬ (region a s).Countable}
  let topCut : Subtype a.cut := ⟨univ, by intro g; simp⟩
  have ht : region a topCut = univ := by
    apply eq_univ_of_forall
    intro e
    obtain ⟨u,_,h⟩ := e.property
    exact (h topCut).mpr (show univ ∈ (u : Filter a.X) from univ_mem)
  refine ⟨F, ⟨topCut, ?_⟩, ?_⟩
  · change ¬ (region a topCut).Countable
    rwa [ht, countable_univ_iff]
  intro s hs
  change ¬ (region a s).Countable at hs
  constructor
  · intro hf
    apply hs
    suffices region a s = ∅ by rw [this]; exact countable_empty
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨u,hu,h⟩ := e.property
    exact (Ultrafilter.compl_mem_iff_notMem.mp (show s.valᶜ ∈ u from
      hu hf.eventually_cofinite_notMem)) ((h s).mp he)
  let C := {t : Subtype a.cut | (region a t).Countable}
  let D := ⋃ t : C, region a t.val
  have hd : D.Countable := countable_iUnion fun t : C => t.property
  have hr : ¬ (region a s \ D).Subsingleton := by
    intro h
    exact hs ((h.countable.union hd).mono (by intro x hx; simp only [mem_union, Set.mem_sdiff]; tauto))
  obtain ⟨e,he,d,hd',hne⟩ := not_subsingleton_iff.mp hr
  have large (t : Subtype a.cut) (p : Ends a.cut) (hp : p ∈ region a s \ D)
      (hp' : p.val t) : meetCut a s t ∈ F := by
    intro hc
    exact hp.2 (mem_iUnion.mpr ⟨⟨meetCut a s t,hc⟩,(regionMeet a s t p).mpr ⟨hp.1,hp'⟩⟩)
  have sep : ∃ t, e.val t ∧ ¬ d.val t := by
    by_contra! h
    exact hne (Subtype.ext (funext fun t => propext ⟨h t, fun k => by
      by_contra l
      exact (regionNeg a t d).mp (h _ ((regionNeg a t e).mpr l)) k⟩))
  obtain ⟨t,ht',hk⟩ := sep
  refine ⟨_,large t e he ht',_,large (negCut a t) d hd' ((regionNeg a t d).mpr hk),
    inter_subset_left, inter_subset_left, ?_⟩
  exact Set.disjoint_left.mpr fun _ x y => y.2 x.2

private theorem branches (h : Splits a) :
    Cardinal.mk (Set ℕ) ≤ Cardinal.mk (Ends a.cut) := by
  obtain ⟨F,⟨s,hs⟩,hf⟩ := h
  let V : F → Set a.X := fun t => t.val.val
  have step (t : F) : ∃ l r : F, V l ⊆ V t ∧ V r ⊆ V t ∧ Disjoint (V l) (V r) := by
    obtain ⟨l,hl,r,hr,k⟩ := (hf _ t.property).2
    exact ⟨⟨l,hl⟩,⟨r,hr⟩,k⟩
  choose L R hLR using step
  let path (p : Set ℕ) : ℕ → F := Nat.rec ⟨s,hs⟩ (fun n t => if n ∈ p then L t else R t)
  have realize (p : Set ℕ) : ∃ e : Ends a.cut, ∀ n, e.val (path p n).val := by
    let f (n : ℕ) := (cofinite : Filter a.X) ⊓ 𝓟 (V (path p n))
    have hm : Antitone f := by
      apply antitone_nat_of_succ_le
      intro n
      apply inf_le_inf_left
      apply Filter.principal_mono.mpr
      change V (if n ∈ p then L (path p n) else R (path p n)) ⊆ _
      split
      · exact (hLR _).1
      · exact (hLR _).2.1
    have hn : NeBot (⨅ n, f n) := by
      apply iInf_neBot_of_directed' (fun i j =>
        ⟨max i j,hm (le_max_left _ _),hm (le_max_right _ _)⟩)
      intro n
      exact (hf _ (path p n).property).1.cofinite_inf_principal_neBot
    obtain ⟨u,hu⟩ := Ultrafilter.exists_le (⨅ n, f n)
    have le (n : ℕ) := hu.trans (iInf_le f n)
    exact ⟨⟨fun t => t.val ∈ u,u,(le 0).trans inf_le_left,fun _ => Iff.rfl⟩,
      fun n => Filter.le_principal_iff.mp ((le n).trans inf_le_right)⟩
  choose E he using realize
  apply Cardinal.mk_le_of_injective (f := E)
  intro p q heq
  obtain ⟨u,_,hu⟩ := (E p).property
  have cross (n : ℕ) : (V (path p n) ∩ V (path q n)).Nonempty := by
    have hq := he q n
    rw [← heq] at hq
    exact Filter.nonempty_of_mem (f := (u : Filter a.X))
      (inter_mem ((hu _).mp (he p n)) ((hu _).mp hq))
  have same (n : ℕ) : path p n = path q n ∧ (n ∈ p ↔ n ∈ q) := by
    have aux (i : ℕ) (hi : path p i = path q i) : i ∈ p ↔ i ∈ q := by
      have hc := cross (i+1)
      change (V (if i ∈ p then L (path p i) else R (path p i)) ∩
        V (if i ∈ q then L (path q i) else R (path q i))).Nonempty at hc
      rw [hi] at hc
      have hd := (hLR (path q i)).2.2
      split_ifs at hc with hp hq hq
      · exact iff_of_true hp hq
      · exact (hc.ne_empty (Set.disjoint_iff_inter_eq_empty.mp hd)).elim
      · exact (hc.ne_empty (Set.disjoint_iff_inter_eq_empty.mp hd.symm)).elim
      · exact iff_of_false hp hq
    suffices k : path p n = path q n from ⟨k,aux n k⟩
    induction n with
    | zero => rfl
    | succ i ih =>
      change (if i ∈ p then L (path p i) else R (path p i)) =
        (if i ∈ q then L (path q i) else R (path q i))
      simp only [ih,aux i ih]
  exact Set.ext fun n => (same n).2
end

theorem countableLaw : CountableLaw := by
  intro G inst fg a
  have hc := countCuts a
  constructor
  · constructor
    · intro h k
      have hle := (branches a k).trans (Cardinal.mk_le_aleph0_iff.mpr h)
      rw [Cardinal.mk_set_nat] at hle
      exact Cardinal.aleph0_lt_continuum.not_ge hle
    · exact fun h => Classical.byContradiction fun k => h (bigSplit a k)
  · intro h
    refine le_antisymm ?_ (branches a (bigSplit a h))
    apply le_trans (Cardinal.mk_le_of_injective
      (show Function.Injective (fun e : Ends a.cut => (e.val : Set (Subtype a.cut))) from
        Subtype.val_injective))
    change Cardinal.mk (Set (Subtype a.cut)) ≤ Cardinal.mk (Set ℕ)
    rw [Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.power_le_power_left (by norm_num) Cardinal.mk_le_aleph0

theorem generatorLaw : GeneratorLaw := by
  intro G inst a S hS s
  refine ⟨fun h g _ => h g, ?_⟩
  intro h g
  let bad (k : G) := {x | ¬ (x ∈ s ↔ a.move k x ∈ s)}
  have cancel (k : G) (x : a.X) : a.move k⁻¹ (a.move k x) = x := by
    rw [← a.mul, mul_inv_cancel, a.unit]
  have inj (k : G) : Function.Injective (a.move k) :=
    Function.LeftInverse.injective (cancel k)
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; exact Subgroup.mem_top g
  refine Subgroup.closure_induction (p := fun k _ => (bad k).Finite) h ?_ ?_ ?_ hg
  · simp [bad, a.unit]
  · intro i j _ _ hi hj
    apply (hi.union (hj.preimage (inj i).injOn)).subset
    intro x hx
    by_cases k : x ∈ bad i
    · exact Or.inl k
    right
    intro he
    apply hx
    rw [a.mul]
    have hx1 : x ∈ s ↔ a.move i x ∈ s := not_not.mp k
    exact hx1.trans he
  · intro i _ hi
    apply (hi.image (a.move i)).subset
    intro x hx
    have he : a.move i (a.move i⁻¹ x) = x := by rw [← a.mul, inv_mul_cancel, a.unit]
    refine ⟨a.move i⁻¹ x, ?_, he⟩
    intro k
    apply hx
    change a.move i⁻¹ x ∈ s ↔ a.move i (a.move i⁻¹ x) ∈ s at k
    rw [he] at k
    exact k.symm

end OMA.S_mo_512887

open OMA.S_mo_512887

theorem OMA.solution : type_of% @OMA.S_mo_512887.main :=
  ⟨generatorLaw, finiteLaw, countableLaw, spectrumLaw, grigNo, Lamp.lampNo⟩
