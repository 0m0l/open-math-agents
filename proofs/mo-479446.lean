import OMAStatements.S_mo_479446

open OMA.S_mo_479446 FirstOrder FirstOrder.Language

namespace OMA.P_mo_479446

private lemma exists_infinite_fiber_nat {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ a : α, (f ⁻¹' {a}).Infinite := by
  by_contra h
  push Not at h
  have hfin : (Set.univ : Set ℕ).Finite := by
    have hunion : (Set.univ : Set ℕ) = ⋃ a : α, f ⁻¹' {a} := by
      ext i; simp
    rw [hunion]
    exact Set.finite_iUnion h
  exact Set.infinite_univ hfin

private lemma bf_realize_iff {L : Language} {n : ℕ} (φ : L.Formula (Fin n))
    {A : Type*} [L.Structure A] (v : Fin n → A) :
    let e : Fin n ≃ Fin (0 + n) := finCongr (Nat.zero_add n).symm
    let bf : L.BoundedFormula Empty (0 + n) :=
      BoundedFormula.relabel (fun i => Sum.inr (e i)) (Formula.not φ)
    bf.Realize default (v ∘ e.symm) ↔ ¬ φ.Realize v := by
  intro e bf
  simp only [bf, BoundedFormula.realize_relabel, Formula.Realize, BoundedFormula.realize_not]
  have hcomp1 : Sum.elim (default : Empty → A) ((v ∘ e.symm) ∘ Fin.castAdd 0) ∘ (fun i => Sum.inr (e i)) = v := by
    funext i; simp
  have hcomp2 : (v ∘ e.symm) ∘ (Fin.natAdd (0 + n) : Fin 0 → Fin (0 + n + 0)) = default := by
    funext i; exact Fin.elim0 i
  rw [hcomp1, hcomp2]

private lemma realized_of_mem_completeType {L : Language} {M : Type} [L.Structure M] [Nonempty M]
    {n : ℕ} (t : (L.completeTheory M).CompleteType (Fin n)) (φ : L.Formula (Fin n))
    (hφ : Formula.equivSentence φ ∈ t) : ∃ v : Fin n → M, φ.Realize v := by
  by_contra hno
  push Not at hno
  obtain ⟨N⟩ := t.isMaximal'.1
  let : L.Structure N := (L.lhomWithConstants (Fin n)).reduct N
  have : (L.lhomWithConstants (Fin n)).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
  have hN_φ : N ⊨ Formula.equivSentence φ := N.is_model.realize_of_mem _ hφ
  have hN_T : N ⊨ L.completeTheory M := by
    have hsub := t.subset'
    exact (LHom.onTheory_model (L.lhomWithConstants (Fin n)) (L.completeTheory M)).mp
      (Theory.Model.mono N.is_model hsub)
  let e : Fin n ≃ Fin (0 + n) := finCongr (Nat.zero_add n).symm
  let bf : L.BoundedFormula Empty (0 + n) :=
    BoundedFormula.relabel (fun i => Sum.inr (e i)) (Formula.not φ)
  have hM_alls : M ⊨ bf.alls := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro xs
    have h := (bf_realize_iff φ (xs ∘ e)).mpr (hno (xs ∘ e))
    have heq : (xs ∘ e) ∘ e.symm = xs := by funext i; simp
    rwa [heq] at h
  have hmem_T : bf.alls ∈ L.completeTheory M := hM_alls
  have hN_alls : N ⊨ bf.alls := hN_T.realize_of_mem _ hmem_T
  rw [Sentence.Realize, BoundedFormula.realize_alls] at hN_alls
  rw [Formula.realize_equivSentence] at hN_φ
  let vN : Fin n → N := fun a => (L.con a : N)
  have h1 := hN_alls (vN ∘ e.symm)
  exact (bf_realize_iff φ vN).mp h1 hN_φ

private lemma finite_completeType_iff_recurrent (L : Language) (M : Type) [L.Structure M]
    [Nonempty M] :
    (∀ n : ℕ, Finite ((L.completeTheory M).CompleteType (Fin n))) ↔ Recurrent L M := by
  constructor
  · intro hfin n φ hsat
    have : Finite ((L.completeTheory M).CompleteType (Fin n)) := hfin n
    choose v hv using hsat
    let f : ℕ → (L.completeTheory M).CompleteType (Fin n) := fun i =>
      (L.completeTheory M).typeOf (v i)
    obtain ⟨p, hp⟩ := exists_infinite_fiber_nat f
    obtain ⟨i₀, hi₀⟩ := hp.nonempty
    refine ⟨v i₀, hp.mono fun i hi => ?_⟩
    have heq : (L.completeTheory M).typeOf (v i) = (L.completeTheory M).typeOf (v i₀) :=
      hi.trans hi₀.symm
    have hmem : Formula.equivSentence (φ i) ∈ (L.completeTheory M).typeOf (v i) :=
      Theory.CompleteType.mem_typeOf.mpr (by simpa using hv i)
    rw [heq] at hmem
    simpa using Theory.CompleteType.mem_typeOf.mp hmem
  · intro hrec n
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let State := { S : Set ((L.completeTheory M).CompleteType (Fin n)) // S.Infinite }
    have hstep : ∀ s : State,
        ∃ ψ : L.Formula (Fin n),
          (s.1 ∩ {t | Formula.equivSentence ψ ∈ t}).Infinite ∧
          (s.1 ∩ {t | Formula.equivSentence (∼ψ) ∈ t}).Nonempty := by
      intro ⟨S, hS⟩
      obtain ⟨p, hp, q, hq, hpq⟩ := hS.nontrivial
      have hex : ∃ ψ : L.Formula (Fin n),
          Formula.equivSentence ψ ∈ p ∧ Formula.equivSentence ψ ∉ q := by
        by_contra h
        push Not at h
        apply hpq
        apply SetLike.coe_injective
        ext s
        let ψ := Formula.equivSentence.symm s
        have hs : s = Formula.equivSentence ψ := (Formula.equivSentence.apply_symm_apply s).symm
        rw [hs]
        constructor
        · exact h ψ
        · intro hψq
          by_contra hψp
          have hnotp : Formula.equivSentence (∼ψ) ∈ p := by
            rw [Formula.equivSentence_not]
            exact (p.not_mem_iff _).mpr hψp
          have hnotq : Formula.equivSentence (∼ψ) ∈ q := h (∼ψ) hnotp
          rw [Formula.equivSentence_not] at hnotq
          exact ((q.not_mem_iff _).mp hnotq) hψq
      rcases hex with ⟨ψ, hψp, hψq⟩
      have hnotq : Formula.equivSentence (∼ψ) ∈ q := by
        rw [Formula.equivSentence_not]
        exact (q.not_mem_iff _).mpr hψq
      have hunion : S = (S ∩ {t | Formula.equivSentence ψ ∈ t}) ∪
          (S ∩ {t | Formula.equivSentence (∼ψ) ∈ t}) := by
        ext t
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro ht
          by_cases h : Formula.equivSentence ψ ∈ t
          · exact Or.inl ⟨ht, h⟩
          · refine Or.inr ⟨ht, ?_⟩
            rw [Formula.equivSentence_not]
            exact (t.not_mem_iff _).mpr h
        · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      have hinf_or : (S ∩ {t | Formula.equivSentence ψ ∈ t}).Infinite ∨
          (S ∩ {t | Formula.equivSentence (∼ψ) ∈ t}).Infinite := by
        by_contra hboth
        push Not at hboth
        exact hS (hunion ▸ hboth.1.union hboth.2)
      rcases hinf_or with h1 | h2
      · exact ⟨ψ, h1, ⟨q, hq, hnotq⟩⟩
      · refine ⟨∼ψ, h2, ⟨p, hp, ?_⟩⟩
        change Formula.equivSentence (∼∼ψ) ∈ p
        rw [Formula.equivSentence_not, p.not_mem_iff]
        intro hnotp
        rw [Formula.equivSentence_not] at hnotp
        exact ((p.not_mem_iff _).mp hnotp) hψp
    choose splitF hsplit_inf hsplit_ne using hstep
    let seq : ℕ → State := Nat.rec ⟨Set.univ, Set.infinite_univ⟩
      (fun _ s => ⟨s.1 ∩ {t | Formula.equivSentence (splitF s) ∈ t}, hsplit_inf s⟩)
    let θ : ℕ → L.Formula (Fin n) := fun k => splitF (seq k)
    let conj : ℕ → L.Formula (Fin n) := Nat.rec ⊤ (fun k acc => acc ⊓ θ k)
    let φ : ℕ → L.Formula (Fin n) := fun k => conj k ⊓ ∼(θ k)
    have mem_of_models : ∀ (t : (L.completeTheory M).CompleteType (Fin n))
        (σ : L[[Fin n]].Sentence),
        (∀ (N : Theory.ModelType (t : L[[Fin n]].Theory)), N ⊨ σ) → σ ∈ t := by
      intro t σ h
      by_contra hnot
      have hneg : Formula.not σ ∈ t := (t.not_mem_iff σ).mpr hnot
      obtain ⟨N⟩ := t.isMaximal'.1
      exact (N.is_model.realize_of_mem _ hneg) (h N)
    have hconj_mem : ∀ k (t : (L.completeTheory M).CompleteType (Fin n)),
        t ∈ (seq k).1 → Formula.equivSentence (conj k) ∈ t := by
      intro k
      induction k with
      | zero =>
        intro t _
        apply mem_of_models
        intro N
        let : L.Structure N := (L.lhomWithConstants (Fin n)).reduct N
        have : (L.lhomWithConstants (Fin n)).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
        rw [Formula.realize_equivSentence]
        change (⊤ : L.Formula (Fin n)).Realize _
        rw [Formula.realize_top]
        trivial
      | succ k ih =>
        intro t ht
        have h1 : Formula.equivSentence (conj k) ∈ t := ih t ht.1
        have h2 : Formula.equivSentence (θ k) ∈ t := ht.2
        apply mem_of_models
        intro N
        let : L.Structure N := (L.lhomWithConstants (Fin n)).reduct N
        have : (L.lhomWithConstants (Fin n)).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
        have h1' : N ⊨ Formula.equivSentence (conj k) := N.is_model.realize_of_mem _ h1
        have h2' : N ⊨ Formula.equivSentence (θ k) := N.is_model.realize_of_mem _ h2
        rw [Formula.realize_equivSentence] at h1' h2' ⊢
        change (conj k ⊓ θ k).Realize _
        rw [Formula.realize_inf]
        exact ⟨h1', h2'⟩
    have hsat : ∀ k, ∃ v : Fin n → M, (φ k).Realize v := by
      intro k
      obtain ⟨t, htS, htnot⟩ := hsplit_ne (seq k)
      have hmem : Formula.equivSentence (φ k) ∈ t := by
        have h1 : Formula.equivSentence (conj k) ∈ t := hconj_mem k t htS
        have h2 : Formula.equivSentence (∼(θ k)) ∈ t := htnot
        apply mem_of_models
        intro N
        let : L.Structure N := (L.lhomWithConstants (Fin n)).reduct N
        have : (L.lhomWithConstants (Fin n)).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
        have h1' : N ⊨ Formula.equivSentence (conj k) := N.is_model.realize_of_mem _ h1
        have h2' : N ⊨ Formula.equivSentence (∼(θ k)) := N.is_model.realize_of_mem _ h2
        rw [Formula.realize_equivSentence] at h1' h2' ⊢
        change (conj k ⊓ ∼(θ k)).Realize _
        rw [Formula.realize_inf]
        exact ⟨h1', h2'⟩
      exact realized_of_mem_completeType t (φ k) hmem
    obtain ⟨v, hv_inf⟩ := hrec n φ hsat
    obtain ⟨j, hj, k, hk, hjk⟩ := hv_inf.nontrivial
    have hlt_contra : ∀ {a b : ℕ}, a < b → (φ a).Realize v → (φ b).Realize v → False := by
      intro a b hab ha hb
      have hnot_a : ¬ (θ a).Realize v := by
        simp only [φ, Formula.realize_inf, Formula.realize_not] at ha
        exact ha.2
      have hconj_real : ∀ m, (conj m).Realize v → ∀ i < m, (θ i).Realize v := by
        intro m
        induction m with
        | zero => intro _ i hi; omega
        | succ m ih =>
          intro hm i hi
          have hm' : (conj m).Realize v ∧ (θ m).Realize v :=
            (Formula.realize_inf (φ := conj m) (ψ := θ m)).mp hm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact ih hm'.1 i hlt
          · exact hm'.2
      simp only [φ, Formula.realize_inf] at hb
      exact hnot_a (hconj_real b hb.1 a hab)
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact hlt_contra hlt hj hk
    · exact hlt_contra hgt hk hj

theorem proof : type_of% @OMA.S_mo_479446.main := by
  intro L M _ _
  constructor
  · rintro ⟨a, b, R, hdef, hord, hfin⟩
    refine ⟨a, b, R, hdef, hord, ?_⟩
    let := interpret R
    exact (finite_completeType_iff_recurrent (oneRel (a + b)) M).mp hfin
  · rintro ⟨a, b, R, hdef, hord, hrec⟩
    refine ⟨a, b, R, hdef, hord, ?_⟩
    let := interpret R
    exact (finite_completeType_iff_recurrent (oneRel (a + b)) M).mpr hrec

end OMA.P_mo_479446

theorem OMA.solution : type_of% @OMA.S_mo_479446.main :=
  OMA.P_mo_479446.proof
