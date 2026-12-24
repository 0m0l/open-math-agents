import OMAReductions.R_CernyConjecture_cerny_conjecture_R2

/-!
Relative entry into a closed set extends the argument for a unique sink
in Volkov's survey, Proposition 3.3. If there are N states outside the
closed set and k current image states outside it, the first entry word
has length at most N-k+1 and decreases k. The total entry cost is at most
N*(N+1)/2. Restrict to states reachable from a reset target, which are
strongly connected. If needed, duplicating one nonsurjective letter keeps
all word actions and makes the restricted automaton unbalanced.
Credit to @mht77 for R2 and @IALatinoamerica for the duplication argument.
-/

namespace CernyClosedSet

open Finset

variable {α σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem eval_closed (M : DFA α σ) (S : Finset σ)
    (hclosed : ∀ x ∈ S, ∀ a, M.step x a ∈ S) (x : σ) (hx : x ∈ S) (w : List α) :
    M.evalFrom x w ∈ S := by
  induction w generalizing x with
  | nil => simpa only [DFA.evalFrom_nil] using hx
  | cons a w ih => exact ih _ (hclosed x hx a)

theorem shortest_entry (M : DFA α σ) (S B : Finset σ) (hB : B ⊆ Sᶜ)
    (hreaches : ∃ x ∈ B, ∃ w : List α, M.evalFrom x w ∈ S) :
    ∃ x ∈ B, ∃ w : List α, M.evalFrom x w ∈ S ∧ w.length ≤ (Sᶜ).card-B.card+1 := by
  classical
  let P (k : ℕ) := ∃ x ∈ B, ∃ w : List α, w.length = k ∧ M.evalFrom x w ∈ S
  obtain ⟨x₀,hx₀,w₀,hw₀⟩ := hreaches
  have hex : ∃ k, P k := ⟨w₀.length,x₀,hx₀,w₀,rfl,hw₀⟩
  obtain ⟨x,hx,w,hlen,hw⟩ := Nat.find_spec hex
  have minimal {y : σ} (hy : y ∈ B) {u : List α} (hu : M.evalFrom y u ∈ S) :
      w.length ≤ u.length := by
    rw [hlen]
    exact Nat.find_min' hex ⟨y,hy,u,rfl,hu⟩
  let pref (i : ℕ) := M.evalFrom x (w.take i)
  have hnotS {i : ℕ} (hi : i < w.length) : pref i ∉ S := by
    intro hs
    have H := minimal hx hs
    simp only [List.length_take,Nat.min_eq_left hi.le] at H
    exact hi.not_ge H
  have hnotB {i : ℕ} (hi : 0 < i) (hwi : i < w.length) : pref i ∉ B := by
    intro hb
    have he : M.evalFrom (pref i) (w.drop i) ∈ S := by
      simpa only [pref,← DFA.evalFrom_of_append,List.take_append_drop] using hw
    have H := minimal hb he
    rw [List.length_drop] at H
    omega
  have repeat_shorter {i j : ℕ} (hij : i < j) (hj : j < w.length) (h : pref i = pref j) :
      False := by
    have he : M.evalFrom x (w.take i ++ w.drop j) ∈ S := by
      rw [DFA.evalFrom_of_append]
      change M.evalFrom (pref i) (w.drop j) ∈ S
      rw [h]
      simpa only [pref,← DFA.evalFrom_of_append,List.take_append_drop] using hw
    have H := minimal hx he
    rw [List.length_append,List.length_take,Nat.min_eq_left (hij.trans hj).le,List.length_drop] at H
    omega
  let f (i : Fin (w.length-1)) := pref (i.val+1)
  have hmaps : Set.MapsTo f (univ : Finset (Fin (w.length-1))) (Sᶜ \ B : Finset σ) := by
    intro i _
    have hi : i.val+1 < w.length := by have := i.isLt; omega
    exact mem_sdiff.mpr ⟨mem_compl.mpr (hnotS hi),hnotB (by omega) hi⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hi : i.val+1 < w.length := by have := i.isLt; omega
    have hj : j.val+1 < w.length := by have := j.isLt; omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hl | heq | hr
    · exact (repeat_shorter (by omega) hj he).elim
    · exact heq
    · exact (repeat_shorter (by omega) hi he.symm).elim
  have hcount := card_le_card_of_injOn f hmaps hinj.injOn
  simp only [card_univ,Fintype.card_fin,card_sdiff_of_subset hB] at hcount
  exact ⟨x,hx,w,hw,by omega⟩


end CernyClosedSet

namespace CernyClosedSet

open Finset

variable {α σ : Type} [Fintype σ] [DecidableEq σ]

theorem entry_budget (M : DFA α σ) (S : Finset σ)
    (hclosed : ∀ x ∈ S, ∀ a, M.step x a ∈ S)
    (hreach : ∀ x : σ, ∃ w : List α, M.evalFrom x w ∈ S)
    (A : Finset σ) :
    ∃ w : List α, (∀ x ∈ A, M.evalFrom x w ∈ S) ∧
      w.length ≤ ∑ j ∈ range (A \ S).card, ((Sᶜ).card-j) := by
  let N := (Sᶜ).card
  let B (A : Finset σ) := A \ S
  let budget (k : ℕ) := ∑ j ∈ range k, (N-j)
  have mono {k l : ℕ} (h : k ≤ l) : budget k ≤ budget l := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)
  have solve (k : ℕ) : ∀ A : Finset σ, (B A).card = k →
      ∃ w : List α, (∀ x ∈ A, M.evalFrom x w ∈ S) ∧ w.length ≤ budget k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hk
      by_cases hzero : k=0
      · have hb : B A = ∅ := card_eq_zero.mp (hk.trans hzero)
        refine ⟨[],fun x hx => ?_,by simp⟩
        rw [DFA.evalFrom_nil]
        by_contra hn
        have hmem : x ∈ B A := mem_sdiff.mpr ⟨hx,hn⟩
        simp [hb] at hmem
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hzero
        have hbne : (B A).Nonempty := card_pos.mp (by omega)
        have hbsubset : B A ⊆ Sᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
        obtain ⟨x₀,hx₀⟩ := hbne
        obtain ⟨x,hx,u,hu,hlen⟩ := shortest_entry M S (B A) hbsubset ⟨x₀,hx₀,hreach x₀⟩
        let image := A.image (fun y => M.evalFrom y u)
        have hsubset : B image ⊆ ((B A).erase x).image (fun y => M.evalFrom y u) := by
          intro z hz
          have him := mem_sdiff.mp hz
          obtain ⟨y,hy,rfl⟩ := mem_image.mp him.1
          have hyS : y ∉ S := fun hs => him.2 (eval_closed M S hclosed y hs u)
          have hyx : y ≠ x := fun he => him.2 (he.symm ▸ hu)
          exact mem_image_of_mem _ (mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hy,hyS⟩⟩)
        have hc : (B image).card ≤ k-1 := by
          have H := (card_le_card hsubset).trans card_image_le
          simpa only [card_erase_of_mem hx,hk] using H
        obtain ⟨v,hv,hvlen⟩ := ih (B image).card (by omega) image rfl
        refine ⟨u++v,fun y hy => ?_,?_⟩
        · rw [DFA.evalFrom_of_append]
          exact hv _ (mem_image_of_mem _ hy)
        · rw [List.length_append]
          have hbudget : budget k = budget (k-1)+(N-(k-1)) := by
            conv_lhs => rw [show k = (k-1)+1 by omega]
            exact sum_range_succ _ _
          have hv' := hvlen.trans (mono hc)
          have hkle : k ≤ N := by simpa only [hk,N] using card_le_card hbsubset
          change u.length ≤ N-(B A).card+1 at hlen
          rw [hk] at hlen
          omega
  exact solve (B A).card A rfl

private theorem double_budget (n : ℕ) : (∑ j ∈ range n, (n-j))*2 = n*(n+1) := by
  have hreflect := sum_range_reflect (fun j : ℕ => j+1) n
  have hsum : (∑ j ∈ range n, (n-j)) = ∑ j ∈ range n, (j+1) := by
    rw [← hreflect]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    omega
  rw [hsum,sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,mul_one,add_mul,
    sum_range_id_mul_two]
  cases n with
  | zero => decide
  | succ k =>
    change (k+1)*k+(k+1)*2=(k+1)*(k+1+1)
    ring

/-- All states can enter a nonempty closed set at the triangular cost of its complement. -/
theorem enter_closed_set (M : DFA α σ) (S : Finset σ)
    (hclosed : ∀ x ∈ S, ∀ a, M.step x a ∈ S)
    (hreach : ∀ x : σ, ∃ w : List α, M.evalFrom x w ∈ S) :
    ∃ w : List α, (∀ x, M.evalFrom x w ∈ S) ∧
      2*w.length ≤ (Sᶜ).card*((Sᶜ).card+1) := by
  obtain ⟨w,hw,hbudget⟩ := entry_budget M S hclosed hreach univ
  have hcompl : (univ \ S : Finset σ) = Sᶜ := rfl
  rw [hcompl] at hbudget
  refine ⟨w,fun x => hw x (mem_univ _),?_⟩
  have hl := Nat.mul_le_mul_right 2 hbudget
  rw [double_budget] at hl
  omega


end CernyClosedSet

namespace CernyClosedSet

open Finset

theorem solve_from_strongly_connected {α σ : Type} [Fintype α] [Fintype σ]
    (M : DFA α σ) (hs : M.IsSynchronizing)
    (solve : ∀ {τ : Type} [Fintype τ] (A : DFA α τ), A.IsSynchronizing →
      (∀ x y : τ, ∃ w : List α, A.evalFrom x w = y) →
      ∃ w : List α, A.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card τ-1)^2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ-1)^2 := by
  classical
  obtain ⟨r,z,hr⟩ := hs
  let S := (univ : Finset σ).filter (fun x => ∃ w : List α, M.evalFrom z w = x)
  have hz : z ∈ S := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have stay (x : σ) (hx : x ∈ S) (a : α) : M.step x a ∈ S := by
    obtain ⟨w,hw⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,w++[a],by
      rw [DFA.evalFrom_of_append,hw,DFA.evalFrom_singleton]⟩
  let A : DFA α S :=
    { step := fun x a => ⟨M.step x a,stay x x.2 a⟩
      start := ⟨z,hz⟩
      accept := fun x => x.val ∈ M.accept }
  have compat (x : S) (w : List α) : (A.evalFrom x w).val = M.evalFrom x.val w := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih => exact ih (A.step x a)
  have syncA : A.IsSynchronizing := by
    refine ⟨r,⟨z,hz⟩,fun x => Subtype.ext ?_⟩
    rw [compat,hr]
  have strong (x y : S) : ∃ w : List α, A.evalFrom x w = y := by
    obtain ⟨w,hw⟩ := (mem_filter.mp y.2).2
    exact ⟨r++w,Subtype.ext (by rw [compat,DFA.evalFrom_of_append,hr,hw])⟩
  obtain ⟨u,hu,hulen⟩ := enter_closed_set M S stay (fun x => ⟨r,by rwa [hr]⟩)
  obtain ⟨w,⟨p,hp⟩,hw⟩ := solve A syncA strong
  refine ⟨u++w,⟨p.val,fun x => ?_⟩,?_⟩
  · rw [DFA.evalFrom_of_append]
    exact (compat ⟨M.evalFrom x u,hu x⟩ w).symm.trans (congrArg Subtype.val (hp _))
  · let k := (Sᶜ).card
    let m := S.card
    have hm : 0 < m := card_pos.mpr ⟨z,hz⟩
    have hcard : Fintype.card σ = k+m := by simp [k,m,card_compl,card_le_univ]
    have hsq : u.length ≤ k^2 := by
      change 2*u.length ≤ k*(k+1) at hulen
      by_cases hk : k=0
      · simp_all
      · have hk' : 1 ≤ k := by omega
        have hmul := Nat.mul_le_mul_left k hk'
        nlinarith
    have hw' : w.length ≤ (m-1)^2 := by simpa only [Fintype.card_coe,m] using hw
    have hsub : k+m-1 = k+(m-1) := by omega
    rw [List.length_append,hcard,hsub]
    have he : (k+(m-1))^2 = k^2+(m-1)^2+2*k*(m-1) := by ring
    omega


end CernyClosedSet

namespace CernyClosedSet

private theorem nonsurjective_letter {α σ : Type} [Fintype σ] (M : DFA α σ)
    (hs : M.IsSynchronizing) (hn : 1 < Fintype.card σ) :
    ∃ a : α, ¬ Function.Surjective (fun x : σ => M.step x a) := by
  by_contra! h
  have inj (w : List α) : Function.Injective (fun x : σ => M.evalFrom x w) := by
    induction w with
    | nil => exact fun _ _ he => he
    | cons a w ih =>
      have hinj := Finite.injective_iff_surjective.mpr (h a)
      intro x y he
      simp only [DFA.evalFrom_cons] at he
      exact hinj (ih he)
  obtain ⟨w,z,hw⟩ := hs
  exact hn.not_ge (Fintype.card_le_one_iff.mpr (fun x y => inj w ((hw x).trans (hw y).symm)))

theorem solve_from_unbalanced {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (hs : M.IsSynchronizing) (hstrong : ∀ x y : σ, ∃ w : List α, M.evalFrom x w = y)
    (solve : ∀ {β : Type} [Fintype β] (A : DFA β σ), A.IsSynchronizing →
      (∀ x y : σ, ∃ w : List β, A.evalFrom x w = y) →
      (¬ ∀ q : σ, Nat.card {t : σ × β // A.step t.1 t.2 = q} = Fintype.card β) →
      ∃ w : List β, A.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ-1)^2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ-1)^2 := by
  classical
  by_cases hb : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α
  · by_cases hn : Fintype.card σ ≤ 1
    · have hset := Fintype.card_le_one_iff.mp hn
      exact ⟨[],⟨M.start,fun x => hset x M.start⟩,by simp⟩
    obtain ⟨a,ha⟩ := nonsurjective_letter M hs (by omega)
    simp only [Function.Surjective] at ha
    push Not at ha
    obtain ⟨q,hq⟩ := ha
    let letter : α ⊕ Unit → α := Sum.elim id fun _ => a
    let B := M.comap letter
    have translate (x : σ) (w : List α) :
        B.evalFrom x (w.map Sum.inl) = M.evalFrom x w := by
      rw [DFA.evalFrom_comap,List.map_map]
      simp [letter,Function.comp_def]
    obtain ⟨w,p,hw⟩ := hs
    have hsB : B.IsSynchronizing := ⟨w.map Sum.inl,p,fun x => (translate x w).trans (hw x)⟩
    have hstrongB (x y : σ) : ∃ w : List (α ⊕ Unit), B.evalFrom x w = y := by
      obtain ⟨v,hv⟩ := hstrong x y
      exact ⟨v.map Sum.inl,(translate x v).trans hv⟩
    let lift (u : {t : σ × α // M.step t.1 t.2 = q}) :
        {t : σ × (α ⊕ Unit) // B.step t.1 t.2 = q} :=
      ⟨(u.val.1,Sum.inl u.val.2),u.property⟩
    have hinj : Function.Injective lift := by
      intro x y he
      apply Subtype.ext
      have hh : (x.val.1,Sum.inl x.val.2) = (y.val.1,Sum.inl y.val.2) :=
        congrArg Subtype.val he
      have hfst : x.val.1 = y.val.1 := congrArg (fun x : σ × (α ⊕ Unit) => x.1) hh
      have hsnd := congrArg (fun x : σ × (α ⊕ Unit) => x.2) hh
      exact Prod.ext hfst (Sum.inl.inj hsnd)
    have hsurj : Function.Surjective lift := by
      rintro ⟨⟨s,b⟩,ht⟩
      cases b with
      | inl v => exact ⟨⟨(s,v),ht⟩,rfl⟩
      | inr j => exact (hq s ht).elim
    have he := Nat.card_congr (Equiv.ofBijective lift ⟨hinj,hsurj⟩)
    have hunbalanced : ¬ ∀ z : σ, Nat.card {t : σ × (α ⊕ Unit) // B.step t.1 t.2 = z} =
        Fintype.card (α ⊕ Unit) := by
      intro hall
      have hh := hall q
      rw [← he,hb q,Fintype.card_sum,Fintype.card_unit] at hh
      omega
    obtain ⟨v,⟨y,hy⟩,hlen⟩ := solve B hsB hstrongB hunbalanced
    exact ⟨v.map letter,⟨y,fun x => (M.evalFrom_comap letter x v).symm.trans (hy x)⟩,
      by simpa using hlen⟩
  · exact solve M hs hstrong hb


end CernyClosedSet

namespace OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R2

open CernyClosedSet

/-- Some letter of the strongly connected automaton has defect at least two. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (∀ x y : σ, ∃ w : List α, M.evalFrom x w = y) →
    (∃ a : α, Nat.card (Set.range (fun x : σ => M.step x a)) < Fintype.card σ-1) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ-1)^2

/-- Every letter of the strongly connected automaton has defect at most one. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (∀ x y : σ, ∃ w : List α, M.evalFrom x w = y) →
    (∀ a : α, Fintype.card σ-1 ≤ Nat.card (Set.range (fun x : σ => M.step x a))) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ-1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R2.H2 := by
  intro h1 h2 α σ _ _ M hs _
  apply solve_from_strongly_connected M hs
  intro τ _ A hsA hStrongA
  apply solve_from_unbalanced A hsA hStrongA
  intro β _ B hsB strongB unbalancedB
  by_cases h : ∃ a : β, Nat.card (Set.range (fun x : τ => B.step x a)) < Fintype.card τ-1
  · exact h1 B hsB unbalancedB strongB h
  · exact h2 B hsB unbalancedB strongB (fun a => Nat.le_of_not_gt (fun ha => h ⟨a,ha⟩))


end OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R2
