import OMAStatements.S_arxiv_2207_08754
import Mathlib

/-!
Extend the order by one top class. Compare the two tagged copies of each
point to reduce a pair of sets. A last class would define the complement
by a continuous section of the strict comparison.
-/

open OMA.S_arxiv_2207_08754 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08754.main := by
  classical
  intro Γ G
  have cp (f g : Cantor → Cantor) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x => pair (f x) (g x)) := by
    apply continuous_pi
    intro n
    by_cases h : n % 2 = 0
    · simp only [pair,h,if_true]
      exact (continuous_apply (n / 2)).comp hf
    · simp only [pair,h,if_false]
      exact (continuous_apply (n / 2)).comp hg
  have fp (x y : Cantor) : fst (pair x y) = x := by
    funext n
    simp [fst,pair]
  have pf (p : Cantor) : pair (fst p) (snd p) = p := by
    funext n
    simp only [pair,fst,snd]
    split <;> congr 1 <;> omega
  have cf : Continuous fst := continuous_pi fun n => continuous_apply (2*n)
  have cs : Continuous snd := continuous_pi fun n => continuous_apply (2*n+1)
  refine ⟨?_, ?_, ?_⟩
  · intro A r L T E
    have lm : L ∈ Γ := G.inter_mem (G.preimage_continuous cf r.mem_A) r.sqLe_mem
    have tm : T ∈ Γ := G.inter_mem (G.preimage_continuous cf r.mem_A) r.sqLt_mem
    have l (x y : Cantor) : pair x y ∈ L ↔ x ∈ A ∧ ((y ∈ A ∧ r.le x y) ∨ y ∉ A) := by
      change fst (pair x y) ∈ A ∧ pair x y ∈ r.sqLeSet ↔ _
      rw [fp]
      by_cases hy : y ∈ A
      · simp [r.left_agree_le y hy,hy]
      · exact ⟨fun h => ⟨h.1,.inr hy⟩,fun h => ⟨h.1,r.overspill_le x h.1 y hy⟩⟩
    have t (x y : Cantor) : pair x y ∈ T ↔
        x ∈ A ∧ ((y ∈ A ∧ r.le x y ∧ ¬ r.le y x) ∨ y ∉ A) := by
      change fst (pair x y) ∈ A ∧ pair x y ∈ r.sqLtSet ↔ _
      rw [fp]
      by_cases hy : y ∈ A
      · simp [r.left_agree_lt y hy,hy]
      · exact ⟨fun h => ⟨h.1,.inr hy⟩,fun h => ⟨h.1,r.overspill_lt x h.1 y hy⟩⟩
    have e (x y : Cantor) : E x y ↔ (y ∈ A → x ∈ A ∧ r.le x y) := by
      change pair y x ∉ T ↔ _
      rw [t]
      by_cases hy : y ∈ A
      · by_cases hx : x ∈ A
        · have := r.pwo.total_on x hx y hy
          simp only [hx,hy]
          tauto
        · simp [hx,hy]
      · simp [hy]
    refine ⟨lm,tm,l,t,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro x y z h k
      rw [l] at h k ⊢
      by_cases hz : z ∈ A
      · exact ⟨h.1,.inl ⟨hz,r.pwo.trans_on x h.1 y k.1 z hz
          (h.2.resolve_right (not_not.mpr k.1)).2 (k.2.resolve_right (not_not.mpr hz)).2⟩⟩
      · exact ⟨h.1,.inr hz⟩
    · intro x y z h k
      rw [t] at h k ⊢
      by_cases hz : z ∈ A
      · obtain ⟨_,u,v⟩ := h.2.resolve_right (not_not.mpr k.1)
        have w := (k.2.resolve_right (not_not.mpr hz)).2.1
        exact ⟨h.1,.inl ⟨hz,r.pwo.trans_on x h.1 y k.1 z hz u w,
          fun a => v (r.pwo.trans_on y k.1 z hz x h.1 w a)⟩⟩
      · exact ⟨h.1,.inr hz⟩
    · intro p
      rw [← pf p,t,l]
      tauto
    · intro y hy x
      simp [l,hy]
    · intro y hy x
      simp [t,hy]
    · intro x hx y hy
      simp [l,t,hx,hy]
    · constructor
      · exact fun x _ => (e x x).mpr fun hx => ⟨hx,r.pwo.refl_on x hx⟩
      · intro x _ y _ z _ h k
        apply (e x z).mpr
        intro hz
        obtain ⟨hy,v⟩ := (e y z).mp k hz
        obtain ⟨hx,u⟩ := (e x y).mp h hy
        exact ⟨hx,r.pwo.trans_on x hx y hy z hz u v⟩
      · intro x _ y _
        rw [e,e]
        by_cases hx : x ∈ A
        · by_cases hy : y ∈ A
          · simpa [hx,hy] using r.pwo.total_on x hx y hy
          · simp [hy]
        · simp [hx]
      · let R := fun a b : (Set.univ : Set Cantor) => E a.val b.val ∧ ¬ E b.val a.val
        have liftAcc (x : A) : Acc R ⟨x.val,trivial⟩ := by
          induction x using r.pwo.wf_strict.induction with
          | h x ih =>
            constructor
            intro y h
            obtain ⟨hy,v⟩ := (e _ _).mp h.1 x.property
            exact ih ⟨y.val,hy⟩ ⟨v,fun w => h.2 ((e _ _).mpr fun _ => ⟨x.property,w⟩)⟩
        constructor
        intro x
        constructor
        intro y h
        have hy : y.val ∈ A := by
          by_contra hn
          exact h.2 ((e _ _).mpr fun a => (hn a).elim)
        exact liftAcc ⟨y.val,hy⟩
    · intro x hx y hy
      simp [e,hx,hy]
    · intro x hx y hy
      simp [e,hx,hy]
    · intro x hx y hy
      simp [e,hx,hy]
    · have h := G.preimage_continuous (cp snd fst cs cf) tm
      simpa [E,Set.preimage] using h
  · intro H A ha B hb
    let S := {x : Cantor | (x 0 = false ∧ tail x ∈ A) ∨ (x 0 = true ∧ tail x ∈ B)}
    obtain ⟨r⟩ := H S (G.clopen_sum_mem ha hb)
    have cc (b : Bool) : Continuous (cons b) := by
      apply continuous_pi
      rintro (_ | n)
      · exact continuous_const
      · exact continuous_apply n
    have tc (b : Bool) (x : Cantor) : tail (cons b x) = x := rfl
    have fa (x : Cantor) : cons false x ∈ S ↔ x ∈ A := by simp [S,cons,tc]
    have fb (x : Cantor) : cons true x ∈ S ↔ x ∈ B := by simp [S,cons,tc]
    let U := (fun x => pair (cons false x) (cons true x)) ⁻¹' r.sqLeSet
    let V := (fun x => pair (cons true x) (cons false x)) ⁻¹' r.sqLtSet
    refine ⟨A ∩ U,G.inter_mem ha (G.preimage_continuous (cp _ _ (cc false) (cc true)) r.sqLe_mem),
      B ∩ V,G.inter_mem hb (G.preimage_continuous (cp _ _ (cc true) (cc false)) r.sqLt_mem),
      Set.inter_subset_left,Set.inter_subset_left,Set.disjoint_left.mpr ?_,?_⟩
    · intro x u v
      exact ((r.left_agree_lt _ ((fa x).mpr u.1) _).mp v.2).2.2
        ((r.left_agree_le _ ((fb x).mpr v.1) _).mp u.2).2
    · ext x
      constructor
      · exact fun h => Or.imp And.left And.left h
      · rintro (a | b)
        · have u := (fa x).mpr a
          by_cases w : cons true x ∈ S
          · by_cases k : r.le (cons false x) (cons true x)
            · exact Or.inl ⟨a,(r.left_agree_le _ w _).mpr ⟨u,k⟩⟩
            · exact Or.inr ⟨(fb x).mp w,(r.left_agree_lt _ u _).mpr
                ⟨w,(r.pwo.total_on _ u _ w).resolve_left k,k⟩⟩
          · exact Or.inl ⟨a,r.overspill_le _ u _ w⟩
        · have w := (fb x).mpr b
          by_cases u : cons false x ∈ S
          · by_cases k : r.le (cons false x) (cons true x)
            · exact Or.inl ⟨(fa x).mp u,(r.left_agree_le _ w _).mpr ⟨u,k⟩⟩
            · exact Or.inr ⟨b,(r.left_agree_lt _ u _).mpr
                ⟨w,(r.pwo.total_on _ u _ w).resolve_left k,k⟩⟩
          · exact Or.inr ⟨b,r.overspill_lt _ w _ u⟩
  · intro A r hn
    have ne : A.Nonempty := by
      by_contra h
      apply hn
      rw [Set.not_nonempty_iff_eq_empty.mp h, Set.compl_empty]
      exact G.univ_mem
    have larger (x : A) : ∃ y : A, r.le x y ∧ ¬ r.le y x := by
      by_contra h
      apply hn
      have eq : Aᶜ = (fun y => pair x.val y) ⁻¹' r.sqLtSet := by
        ext y
        exact ⟨r.overspill_lt _ x.property y, fun k hy =>
          h ⟨⟨y,hy⟩,((r.left_agree_lt y hy x).mp k).2⟩⟩
      rw [eq]
      exact G.preimage_continuous (cp _ _ continuous_const continuous_id) r.sqLt_mem
    let R := pwoQuotLt A r.le r.pwo
    change Order.IsSuccLimit (Ordinal.type R)
    rw [Ordinal.isSuccLimit_iff,Ordinal.type_ne_zero_iff_nonempty,
      Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨⟨Quotient.mk _ ⟨ne.choose,ne.choose_spec⟩⟩,?_⟩
    intro o ho
    obtain ⟨q,rfl⟩ := Ordinal.typein_surj R ho
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨y,hy⟩ := larger x
      exact lt_of_le_of_lt (Order.succ_le_of_lt ((Ordinal.typein_lt_typein R).mpr
        (show R (Quotient.mk _ x) (Quotient.mk _ y) from hy))) (Ordinal.typein_lt_type R _)
