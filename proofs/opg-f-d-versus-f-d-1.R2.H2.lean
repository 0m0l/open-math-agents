import OMAReductions.R_opg_f_d_versus_f_d_1_R2

-- Step opg-f-d-versus-f-d-1.R2.H2: hypothesis H2 of reduction opg-f-d-versus-f-d-1.R2
-- Credit: @vavo

namespace IdentityExpansion
open OMA.S_opg_f_d_versus_f_d_1 Formula
open OMA.R_opg_f_d_versus_f_d_1_R2

private lemma dual (A : Formula) : A.neg.neg = A ∧ A.neg.size = A.size := by
  induction A using (measure (fun a : Formula => sizeOf a)).wf.induction with
  | h A ih =>
    have aux (l : List Formula) (hl : ∀ a ∈ l, sizeOf a < sizeOf A) :
        (l.map neg).map neg = l ∧ (l.map neg).map size = l.map size := by
      rw [List.map_map, List.map_map]
      constructor
      · exact List.map_congr_left (fun a ha => (ih a (hl a ha)).1) |>.trans (List.map_id l)
      · exact List.map_congr_left (fun a ha => (ih a (hl a ha)).2)
    cases A with
    | lit p b => simp [neg, size]
    | conj l | disj l =>
      obtain ⟨e,f⟩ := aux l (fun a ha => by have := List.sizeOf_lt_of_mem ha; simp_wf; omega)
      simp [neg, size, List.map_map, Function.comp_def] at e f ⊢; simp [e]; exact congrArg List.sum (List.map_congr_left f)

private lemma subdepth {x : Formula} {l : List Formula} (hx : x ∈ l) :
    x.depth ≤ (conj l).depth ∧ x.depth ≤ (disj l).depth := by
  have aux (s : List ℕ) (m : ℕ) (hm : m ∈ s) : m ≤ s.foldr max 0 := by
    induction s with
    | nil => contradiction
    | cons a s ih =>
      rcases List.mem_cons.mp hm with rfl|h
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih h)
  rw [depth, depth]
  constructor
  · exact le_trans (Nat.le_add_right _ _) (aux _ _ (List.mem_map_of_mem (List.mem_attach l ⟨x,hx⟩)))
  · exact le_trans (Nat.le_add_right _ _) (aux _ _ (List.mem_map_of_mem (List.mem_attach l ⟨x,hx⟩)))

private lemma term_size {A : Formula} {Γ : Sequent} (ha : A ∈ Γ) : A.size ≤ Γ.size := by
  exact List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem ha)

private def Bounded (d : ℕ) (π : List Sequent) := ∀ Γ ∈ π, ∀ A ∈ Γ, A.depth ≤ d
-- Append derivations using the registered reduction’s weakening argument.
private lemma join {u v : List Sequent} (hu : IsDerivation u) (hv : IsDerivation v) :
    IsDerivation (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons Γ u ih =>
    rw [IsDerivation] at hu
    rw [List.cons_append, IsDerivation]
    exact ⟨ih hu.1, weakenPrev (fun _ ha => List.mem_append_left _ ha) hu.2⟩

private lemma gather (d N : ℕ) (l : List Formula) (T : Formula → Sequent)
    (h : ∀ x ∈ l, ∃ π : List Sequent, T x ∈ π ∧ IsDerivation π ∧ Bounded d π ∧
      proofSize π ≤ 2 * x.size * N) :
    ∃ π : List Sequent, (∀ x ∈ l, T x ∈ π) ∧ IsDerivation π ∧ Bounded d π ∧
      proofSize π ≤ 2 * Sequent.size l * N := by
  induction l with
  | nil => exact ⟨[],by simp,by simp [IsDerivation],by simp [Bounded],by simp [proofSize]⟩
  | cons a l ih =>
    obtain ⟨u,ha,hu,du,su⟩ := h a (by simp)
    obtain ⟨v,hl,hv,dv,sv⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨u ++ v,?_,join hu hv,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (hl _ hx)
    · intro Γ hΓ
      exact (List.mem_append.mp hΓ).elim (du Γ) (dv Γ)
    · simp only [proofSize, List.map_append, List.sum_append, Sequent.size,
        List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul] at *
      exact Nat.add_le_add su sv
-- Reserve N for the extra disjunction line when this identity is used as a child.
private def Expands (d N : ℕ) (A : Formula) : Prop :=
  ∀ Γ : Sequent, Γ.size ≤ N → 2 * A.size ≤ N → (∀ F ∈ Γ, F.depth ≤ d) →
    A ∈ Γ → A.neg ∈ Γ →
      ∃ π : List Sequent, π.head? = some Γ ∧ IsDerivation π ∧ Bounded d π ∧
        proofSize π + N ≤ 2 * A.size * N

private lemma expandConj (d N : ℕ) (l : List Formula) (ih : ∀ a ∈ l, Expands d N a) :
    Expands d N (conj l) := by
  intro Γ hΓ hn hd ha hb
  let B := (conj l).neg
  have bs : B.size = (conj l).size := (dual _).2
  have sz : (conj l).size = 1 + Sequent.size l := by simp [size,Sequent.size]
  have be : B = disj (l.map neg) := by simp [B,neg]
  have bd : B.depth ≤ d := hd B hb
  have branch (x : Formula) (hx : x ∈ l) : ∃ π : List Sequent, [x,B] ∈ π ∧
      IsDerivation π ∧ Bounded d π ∧ proofSize π ≤ 2 * x.size * N := by
    have xs := term_size hx
    have xd := (subdepth hx).1.trans (hd _ ha)
    have hx' : x.neg ∈ l.map neg := List.mem_map_of_mem hx
    have nd := (subdepth hx').2.trans (show (disj (l.map neg)).depth ≤ d by rwa [← be])
    have ns := (dual x).2
    obtain ⟨u,hu,der,dep,cost⟩ := ih x hx [x,x.neg]
      (by simp [Sequent.size]; omega) (by omega) (by simp [xd,nd]) (by simp) (by simp)
    refine ⟨[x,B] :: u,by simp,?_,?_,?_⟩
    · rw [IsDerivation]
      refine ⟨der, Or.inr (.inr (.inr (.inl ⟨l.map neg,by simp [be],x.neg,hx',
        [x,x.neg],by cases u <;> simp_all only [List.head?_nil, List.head?_cons,
          reduceCtorEq, Option.some.injEq, List.mem_cons, true_or],?_⟩)))⟩
      intro f hf
      simp at hf
      rcases hf with rfl|rfl <;> simp
    · intro Δ hΔ
      rcases List.mem_cons.mp hΔ with rfl|h
      · simp [xd,bd]
      · exact dep Δ h
    · change Sequent.size [x,B] + proofSize u ≤ _
      have he : Sequent.size [x,B] = x.size + B.size := by simp [Sequent.size]
      omega
  obtain ⟨v,hv,dv,bv,sv⟩ := gather d N l (fun x => [x,B]) branch
  refine ⟨Γ :: v,rfl,?_,?_,?_⟩
  · rw [IsDerivation]
    refine ⟨dv,Or.inr (.inr (.inl ⟨l,ha,fun x hx => ⟨[x,B],hv x hx,?_⟩⟩))⟩
    intro f hf
    simp at hf
    rcases hf with rfl|rfl
    · simp
    · exact List.mem_cons_of_mem _ hb
  · intro Δ hΔ
    rcases List.mem_cons.mp hΔ with rfl|h
    · exact hd
    · exact bv Δ h
  · change Γ.size + proofSize v + N ≤ _
    rw [sz]
    nlinarith

private lemma expand (d N : ℕ) (A : Formula) : Expands d N A := by
  induction A using (measure Formula.size).wf.induction with
  | h A ih =>
    cases A with
    | lit p b =>
      intro Γ hg hn hd ha hb
      refine ⟨[Γ],rfl,?_,?_,?_⟩
      · rw [IsDerivation]
        refine ⟨by simp [IsDerivation],Or.inl ⟨p,?_⟩⟩
        cases b <;> simp [neg] at hb <;> exact ⟨by assumption, by assumption⟩
      · simpa [Bounded] using hd
      · simp [proofSize, size]
        omega
    | conj l =>
      apply expandConj
      intro x hx
      apply ih x
      change x.size < (conj l).size
      have h := term_size hx
      simpa [size, Sequent.size, Nat.add_comm] using Nat.lt_succ_of_le h
    | disj l =>
      have ht : Expands d N (disj l).neg := by
        have e : (disj l).neg = conj (l.map neg) := by simp [neg]
        rw [e]
        apply expandConj
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        apply ih
        change y.neg.size < (disj l).size
        rw [(dual y).2]
        simpa [size, Sequent.size, Nat.add_comm] using Nat.lt_succ_of_le (term_size hy)
      intro Γ hg hn hd ha hb
      obtain ⟨e,s⟩ := dual (disj l)
      simpa only [s] using ht Γ hg (by rwa [s]) hd hb (by rwa [e])

end IdentityExpansion

open IdentityExpansion OMA.S_opg_f_d_versus_f_d_1 in
theorem OMA.solution : OMA.R_opg_f_d_versus_f_d_1_R2.H2 := by
  intro d Γ hd A ha hb
  have h := term_size ha
  obtain ⟨π,hπ,der,dep,cost⟩ := expand d (2 * Γ.size) A Γ (by omega) (by omega) hd ha hb
  refine ⟨π,hπ,der,dep,?_⟩
  nlinarith [Nat.mul_le_mul_right Γ.size h, 
    Nat.mul_le_mul_left (Γ.size ^ 2) (show 1 ≤ Γ.size by
      have : 0 < A.size := by cases A <;> simp [Formula.size]
      omega)]
