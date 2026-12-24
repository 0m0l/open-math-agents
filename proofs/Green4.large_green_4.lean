import FormalConjectures.GreensOpenProblems.«4»
import Mathlib
section
open Filter Green4 Set
open scoped Topology
namespace OMA.bg
def H1:Prop:=∀ᶠ n:ℕ in atTop,∃ (x:Fin n) (I:Set (Fin n)),
  (n:ℝ)^(-(33:ℝ)/50)≤
    ((extremalFamily x I).ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))
def H2:Prop:=∀ᶠ n:ℕ in atTop,∀S:Set (alternatingGroup (Fin n)),
  ProdFree S→ (n:ℝ)^(-(33:ℝ)/50)≤ (S.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))→
  ∃ (x:Fin n) (I:Set (Fin n)),
    ((S\extremalFamily x I).ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))< (n:ℝ)^(-(33:ℝ)/50)∨
    ((S\ (extremalFamily x I).image (·⁻¹)).ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))<
      (n:ℝ)^(-(33:ℝ)/50)
def H3:Prop:=∀ᶠ n:ℕ in atTop,∀S:Set (alternatingGroup (Fin n)),
  ProdFree S→ (∀ (x:Fin n) (I:Set (Fin n)),(extremalFamily x I).ncard≤S.ncard)→
  (∃ (x:Fin n) (I:Set (Fin n)),
    ((S\extremalFamily x I).ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))< (n:ℝ)^(-(33:ℝ)/50)∨
    ((S\ (extremalFamily x I).image (·⁻¹)).ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))<
      (n:ℝ)^(-(33:ℝ)/50))→
  ∃ (x:Fin n) (I:Set (Fin n)),S⊆extremalFamily x I∨S⊆ (extremalFamily x I).image (·⁻¹)
theorem cE {n:ℕ} (x:Fin n) (I:Set (Fin n)):
    ProdFree (extremalFamily x I):=by
  intro a ha b hb hab
  have a0:a.val (b.val x)∈I.image a.val:=⟨b.val x,hb.1,rfl⟩
  exact Set.disjoint_left.mp ha.2 a0 hab.1
theorem cz {G:Type*} [Group G] {S:Set G} (h:ProdFree S):
    ProdFree (S.image (·⁻¹)):=by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ⟨c,hc,he⟩
  apply h b hb a ha
  have hc':c=b*a:=by
    simpa using congrArg (fun d:G↦d⁻¹) he
  simpa only [hc'] using hc
theorem main:H1→H2→H3→type_of%@Green4.large_green_4:=by
  intro lower a0 ab
  filter_upwards [lower,a0,ab] with n hn aa af
  intro S hS
  have hs (T:Set (alternatingGroup (Fin n))) (hT:ProdFree T):T.ncard≤S.ncard:=by
    by_contra! nh
    exact (not_le_of_gt nh) (hS.2 hT nh.le)
  obtain ⟨x,I,hI⟩:=hn
  have size: (n:ℝ)^(-(33:ℝ)/50)≤ (S.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n)):=
    hI.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast hs _ (cE x I)) (by positivity))
  obtain ⟨y,J,h⟩:=af S hS.1 (fun z K↦hs _ (cE z K)) (aa S hS.1 size)
  refine ⟨y,J,?_⟩
  rcases h with h|h
  · exact Or.inl (Set.eq_of_subset_of_ncard_le h (hs _ (cE y J)))
  · exact Or.inr (Set.eq_of_subset_of_ncard_le h (hs _ (cz (cE y J))))
end OMA.bg
end
section
namespace OMA.bj
open Finset Filter
open scoped Classical
private def aI {n:ℕ} (x:Fin n) (I:Finset (Fin n)):Finset (Equiv.Perm (Fin n)):=
  Finset.univ.filter (fun p:Equiv.Perm (Fin n)=>p x∈I∧Disjoint (I.image p) I)
private lemma iR {n:ℕ} (x:Fin n) (I:Finset (Fin n))
    (p:Equiv.Perm (Fin n)):
    p∈aI x I↔
      p x∈ (I:Set (Fin n))∧Disjoint ((I:Set (Fin n)).image p) (I:Set (Fin n)):=by
  simp only [aI,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_coe,
    ←Finset.coe_image,Finset.disjoint_coe]
private lemma fW {n:ℕ} (x:Fin n) (I:Finset (Fin n))
    (a b:Fin n) (hab:a≠b) (bP:a≠x) (bS:b≠x) (aP:a∉I) (aS:b∉I):
    2* ((aI x I).filter (fun p=>p∈alternatingGroup (Fin n))).card=
      (aI x I).card:=by
  let τ:Equiv.Perm (Fin n):=Equiv.swap a b
  have af:Equiv.Perm.sign τ=-1:=Equiv.Perm.sign_swap hab
  have an:∀p:Equiv.Perm (Fin n),p∈aI x I→p*τ∈aI x I:=by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨bW,aW⟩
    rw [aI,Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [Equiv.Perm.coe_mul,Function.comp_apply,τ,
        Equiv.swap_apply_of_ne_of_ne bP.symm bS.symm]
      exact bW
    · have bc:I.image (p*τ)=I.image p:=by
        ext y
        simp only [Finset.mem_image,Equiv.Perm.coe_mul,Function.comp_apply]
        constructor
        · rintro ⟨z,hz,rfl⟩
          have aa:z≠a:=fun h=>aP (h▸hz)
          have ab:z≠b:=fun h=>aS (h▸hz)
          exact ⟨z,hz,by simp [τ,Equiv.swap_apply_of_ne_of_ne aa ab]⟩
        · rintro ⟨z,hz,rfl⟩
          have aa:z≠a:=fun h=>aP (h▸hz)
          have ab:z≠b:=fun h=>aS (h▸hz)
          exact ⟨z,hz,by simp [τ,Equiv.swap_apply_of_ne_of_ne aa ab]⟩
      rw [bc]
      exact aW
  have cf: ((aI x I).filter (fun p=>p∈alternatingGroup (Fin n))).card=
      ((aI x I).filter (fun p=>p∉alternatingGroup (Fin n))).card:=by
    refine Finset.card_bij (fun p _=>p*τ) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨a0,ar⟩
      rw [Finset.mem_filter]
      refine ⟨an p a0, ?_⟩
      rw [Equiv.Perm.mem_alternatingGroup] at ar⊢
      rw [map_mul,ar,af,one_mul]
      decide
    · intro p₁ _ p₂ _ heq
      exact mul_right_cancel heq
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨a0,aN⟩
      refine ⟨σ*τ, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨an σ a0, ?_⟩
        rw [Equiv.Perm.mem_alternatingGroup] at aN⊢
        rw [map_mul,af]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | ba
        · exact absurd h1 aN
        · rw [ba];decide
      · rw [mul_assoc,Equiv.swap_mul_self,mul_one]
  have ca:=Finset.card_filter_add_card_filter_not (s:=aI x I)
    (fun p=>p∈alternatingGroup (Fin n))
  omega
private lemma iN {n k:ℕ} (hk:2*k+1≤n)
    (x:Fin n) (I:Finset (Fin n)) (ca:x∉I) (bP:I.card=k):
    (aI x I).card=
      k* ((n-k).descFactorial k)* (n-1-k).factorial:=by
  classical
  let S:Finset (Fin n):=insert x I
  have bS:S.card=k+1:=by rw [Finset.card_insert_of_notMem ca,bP]
  let E:Finset (S↪Fin n):=Finset.univ.filter (fun f:S↪Fin n=>
    f ⟨x,Finset.mem_insert_self x I⟩∈I∧
    ∀z:S,z.1∈I→f z∉I)
  have d6:E.card=k* (n-k).descFactorial k:=by
    let target:=I×ˢ (Finset.univ:Finset (I↪ (Iᶜ:Finset (Fin n))))
    have ba:E.card=target.card:=by
      refine Finset.card_bij
        (fun f hf=>
          (f ⟨x,Finset.mem_insert_self x I⟩,
           ⟨fun z=> ⟨f ⟨z.1,Finset.mem_insert_of_mem z.2⟩,
              Finset.mem_compl.mpr ((Finset.mem_filter.mp hf).2.2 ⟨z.1,Finset.mem_insert_of_mem z.2⟩ z.2)⟩,
            fun ab af h=>by
              have h1:f ⟨ab.1,Finset.mem_insert_of_mem ab.2⟩=f ⟨af.1,Finset.mem_insert_of_mem af.2⟩:=
                congrArg Subtype.val h
              have h2:=f.injective h1
              exact Subtype.ext (congrArg (Subtype.val:S→Fin n) h2)⟩))
        ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_product]
        exact ⟨(Finset.mem_filter.mp hf).2.1,Finset.mem_univ _⟩
      · intro f₁ _ f₂ _ heq
        rcases Prod.mk.inj heq with ⟨dW,df⟩
        apply DFunLike.ext
        rintro ⟨z,hz⟩
        rcases Finset.mem_insert.mp hz with rfl | a0
        · exact dW
        · have aN:=congrArg (fun g:I↪ (Iᶜ:Finset (Fin n))=> (g ⟨z,a0⟩).1) df
          exact aN
      · rintro ⟨y,g⟩ dS
        rcases Finset.mem_product.mp dS with ⟨ar,_⟩
        let aa:S→Fin n:=fun z=>
          if hz:z.1=x then y else (g ⟨z.1,(Finset.mem_insert.mp z.2).resolve_left hz⟩).1
        have dN:Function.Injective aa:=by
          intro ab af heq
          dsimp only [aa] at heq
          by_cases h1:ab.1=x<;>by_cases h2:af.1=x
          · exact Subtype.ext (h1.trans h2.symm)
          · simp only [dif_pos h1,dif_neg h2] at heq
            have hnot: (g ⟨af.1,(Finset.mem_insert.mp af.2).resolve_left h2⟩).1∉I:=
              Finset.mem_compl.mp (g _).2
            exact absurd (heq▸ar) hnot
          · simp only [dif_neg h1,dif_pos h2] at heq
            have hnot: (g ⟨ab.1,(Finset.mem_insert.mp ab.2).resolve_left h1⟩).1∉I:=
              Finset.mem_compl.mp (g _).2
            exact absurd (heq.symm▸ar) hnot
          · simp only [dif_neg h1,dif_neg h2] at heq
            have hg:=g.injective (Subtype.ext heq)
            exact Subtype.ext (congrArg (Subtype.val:I→Fin n) hg)
        refine ⟨⟨aa,dN⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · change aa ⟨x,Finset.mem_insert_self x I⟩∈I
            simp [aa,ar]
          · intro z a0
            change aa z∉I
            have cf:z.1≠x:=fun h=>ca (h▸a0)
            simp only [aa,dif_neg cf]
            exact Finset.mem_compl.mp (g _).2
        · apply Prod.ext
          · change aa ⟨x,Finset.mem_insert_self x I⟩=y
            simp [aa]
          · apply DFunLike.ext
            rintro ⟨z,a0⟩
            apply Subtype.ext
            change aa ⟨z,Finset.mem_insert_of_mem a0⟩=(g ⟨z,a0⟩).1
            have cf:z≠x:=fun h=>ca (h▸a0)
            simp [aa,dif_neg cf]
    rw [ba,Finset.card_product,bP,Finset.card_univ,Fintype.card_embedding_eq,
      Fintype.card_coe,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,bP]
  let restrict:Equiv.Perm (Fin n)→ (S↪Fin n):=fun p=>
    ⟨fun z=>p z.1,fun ab af h=>Subtype.ext (p.injective h)⟩
  have dP:∀p∈aI x I,restrict p∈E:=by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨bW,dL⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,bW, ?_⟩
    intro z a0
    exact Finset.disjoint_left.mp dL (Finset.mem_image_of_mem p a0)
  have da:∀f∈E,((aI x I).filter (fun p=>restrict p=f)).card=
      (n-1-k).factorial:=by
    intro f hf
    let bc:Finset (Fin n):=Finset.univ.image f
    have dc:bc.card=k+1:=by
      rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Fintype.card_coe,bS]
    have ct: (Sᶜ:Finset (Fin n)).card=(bcᶜ:Finset (Fin n)).card:=by
      rw [Finset.card_compl,Finset.card_compl,Fintype.card_fin,bS,dc]
    have cr: (Sᶜ:Finset (Fin n)).card=n-1-k:=by
      rw [Finset.card_compl,Fintype.card_fin,bS];omega
    let eqv: (Sᶜ:Finset (Fin n))≃ (bcᶜ:Finset (Fin n)):=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe,ct])
    have ba: ((aI x I).filter (fun p=>restrict p=f)).card=
        (Finset.univ:Finset (Equiv.Perm (Sᶜ:Finset (Fin n)))).card:=by
      refine Finset.card_bij
        (fun p hp=>
          ⟨fun u=>eqv.symm ⟨p u.1,by
              rw [Finset.mem_compl]
              intro aP
              rcases Finset.mem_image.mp aP with ⟨z,_,eb⟩
              have aW:restrict p=f:=(Finset.mem_filter.mp hp).2
              have an:p z.1=f z:=congrArg (fun g=>g z) aW
              have heq:z.1=u.1:=p.injective (an.trans eb)
              exact (Finset.mem_compl.mp u.2) (heq▸z.2)⟩,
           fun u=> ⟨p.symm (eqv u).1,by
              rw [Finset.mem_compl]
              intro aP
              have aW:restrict p=f:=(Finset.mem_filter.mp hp).2
              have an:p (p.symm (eqv u).1)=f ⟨p.symm (eqv u).1,aP⟩:=
                congrArg (fun g=>g ⟨p.symm (eqv u).1,aP⟩) aW
              rw [Equiv.apply_symm_apply] at an
              exact (Finset.mem_compl.mp (eqv u).2)
                (an▸Finset.mem_image_of_mem f (Finset.mem_univ _))⟩,
           fun u=>by
             apply Subtype.ext
             dsimp only
             rw [Equiv.apply_symm_apply]
             exact p.symm_apply_apply u.1,
           fun u=>by
             apply eqv.injective
             rw [Equiv.apply_symm_apply]
             apply Subtype.ext
             exact p.apply_symm_apply (eqv u).1⟩)
        ?_ ?_ ?_
      · intro _ _;exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1:restrict p₁=f:=(Finset.mem_filter.mp hp₁).2
        have h2:restrict p₂=f:=(Finset.mem_filter.mp hp₂).2
        apply DFunLike.ext
        intro z
        by_cases hz:z∈S
        · have ec:p₁ z=f ⟨z,hz⟩:=congrArg (fun g=>g ⟨z,hz⟩) h1
          have ei:p₂ z=f ⟨z,hz⟩:=congrArg (fun g=>g ⟨z,hz⟩) h2
          exact ec.trans ei.symm
        · have ej:z∈Sᶜ:=Finset.mem_compl.mpr hz
          have aN:=congrArg (fun σ=> (eqv (σ ⟨z,ej⟩)).1) heq
          simpa using aN
      · intro σ _
        let fwd:Fin n→Fin n:=fun z=>
          if hz:z∈S then f ⟨z,hz⟩ else (eqv (σ ⟨z,Finset.mem_compl.mpr hz⟩)).1
        have d1:Function.Injective fwd:=by
          intro ab af heq
          dsimp only [fwd] at heq
          by_cases h1:ab∈S<;>by_cases h2:af∈S
          · simp only [dif_pos h1,dif_pos h2] at heq
            exact congrArg (Subtype.val:S→Fin n) (f.injective heq)
          · simp only [dif_pos h1,dif_neg h2] at heq
            exact absurd (heq▸Finset.mem_image_of_mem f (Finset.mem_univ (⟨ab,h1⟩:S)))
              (Finset.mem_compl.mp (eqv _).2)
          · simp only [dif_neg h1,dif_pos h2] at heq
            exact absurd (heq.symm▸Finset.mem_image_of_mem f (Finset.mem_univ (⟨af,h2⟩:S)))
              (Finset.mem_compl.mp (eqv _).2)
          · simp only [dif_neg h1,dif_neg h2] at heq
            have aN:=σ.injective (eqv.injective (Subtype.ext heq))
            exact congrArg (Subtype.val: (Sᶜ:Finset (Fin n))→Fin n) aN
        let p:Equiv.Perm (Fin n):=Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp d1)
        have aS:restrict p=f:=by
          apply DFunLike.ext
          intro z
          change fwd z.1=f z
          simp [fwd,z.2]
        refine ⟨p, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨?_,aS⟩
          rw [aI,Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · have ek:=(Finset.mem_filter.mp hf).2.1
            have bW:p x=f ⟨x,Finset.mem_insert_self x I⟩:=
              congrArg (fun g=>g ⟨x,Finset.mem_insert_self x I⟩) aS
            rwa [bW]
          · rw [Finset.disjoint_left]
            intro y ea ar
            rcases Finset.mem_image.mp ea with ⟨z,a0,rfl⟩
            have an:p z=f ⟨z,Finset.mem_insert_of_mem a0⟩:=
              congrArg (fun g=>g ⟨z,Finset.mem_insert_of_mem a0⟩) aS
            rw [an] at ar
            exact (Finset.mem_filter.mp hf).2.2 ⟨z,Finset.mem_insert_of_mem a0⟩ a0 ar
        · apply DFunLike.ext
          intro u
          apply eqv.injective
          apply Subtype.ext
          change (eqv (eqv.symm ⟨p u.1,_⟩)).1=(eqv (σ u)).1
          rw [Equiv.apply_symm_apply]
          change fwd u.1=(eqv (σ u)).1
          have hnot:u.1∉S:=Finset.mem_compl.mp u.2
          simp [fwd,dif_neg hnot]
    rw [ba,Finset.card_univ,Fintype.card_perm,Fintype.card_coe,cr]
  have hsum:=Finset.card_eq_sum_card_fiberwise dP
  rw [hsum,Finset.sum_congr rfl da,Finset.sum_const,smul_eq_mul,d6]
private lemma fI {m k:ℕ} (hk:k≤ m):
    m.descFactorial k* (m-k).factorial=m.factorial:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Nat.descFactorial_succ,mul_assoc,mul_comm (m-k),mul_assoc]
    have aa: (m-k)* (m- (k+1)).factorial=(m-k).factorial:=by
      have a0:m-k=(m- (k+1))+1:=by omega
      conv_rhs=>rw [a0,Nat.factorial_succ]
      rw [←a0]
    rw [mul_comm (m- (k+1)).factorial (m-k),aa]
    exact ih (by omega)
private lemma jN {n k:ℕ} (hk:2*k≤n):
    ((n-k).descFactorial k:ℝ)* ((n-1-k).factorial:ℝ)/ (n.factorial:ℝ)≥
      (1/ (n:ℝ))* (1- (k:ℝ)/ ((n-k:ℕ):ℝ))^k:=by
  by_cases af:n=0
  · subst af
    have ab:k=0:=by omega
    subst ab;simp
  have aS: (0:ℝ)< (n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero af
  have aa: (0:ℝ)< ((n-k:ℕ):ℝ):=by
    have :0<n-k:=by omega
    exact_mod_cast this
  have ba: ((n-k).descFactorial k:ℝ)* ((n-1-k).factorial:ℝ)/ (n.factorial:ℝ)=
      (1/ (n:ℝ))* (∏j∈Finset.range k,((n-k-j:ℕ):ℝ)/ ((n-1-j:ℕ):ℝ)):=by
    have h1: ((n-k).descFactorial k:ℝ)=∏j∈Finset.range k,((n-k-j:ℕ):ℝ):=by
      rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    have h2: (n.factorial:ℝ)=
        (n:ℝ)* (∏j∈Finset.range k,((n-1-j:ℕ):ℝ))* ((n-1-k).factorial:ℝ):=by
      have a0:n.factorial=n* (n-1).descFactorial k* (n-1-k).factorial:=by
        have aW:n.factorial=n* (n-1).factorial:=by
          cases n with
          | zero=>contradiction
          | succ m=>simp [Nat.factorial_succ]
        rw [aW,mul_assoc,fI (by omega)]
      rw [a0,Nat.descFactorial_eq_prod_range]
      push_cast
      rfl
    have aN: ((n-1-k).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
    have ar: (∏j∈Finset.range k,((n-1-j:ℕ):ℝ))≠0:=by
      refine Finset.prod_ne_zero_iff.mpr fun j hj=> ?_
      have bP:=Finset.mem_range.mp hj
      have :0<n-1-j:=by omega
      exact_mod_cast this.ne'
    rw [h1,h2,Finset.prod_div_distrib]
    field_simp [aS.ne',aN,ar]
  rw [ba]
  gcongr
  have bc:∀j∈Finset.range k,
      1- (k:ℝ)/ ((n-k:ℕ):ℝ)≤ ((n-k-j:ℕ):ℝ)/ ((n-1-j:ℕ):ℝ):=by
    intro j hj
    have bP:=Finset.mem_range.mp hj
    have an: (0:ℝ)< ((n-1-j:ℕ):ℝ):=by
      have :0<n-1-j:=by omega
      exact_mod_cast this
    rw [le_div_iff₀ an,sub_mul,one_mul,div_mul_eq_mul_div,sub_le_iff_le_add]
    have bS: ((n-1-j:ℕ):ℝ)- ((n-k-j:ℕ):ℝ)=(k:ℝ)-1:=by
      have a0: (n-k-j)+k=(n-1-j)+1:=by omega
      have hcast: ((n-k-j:ℕ):ℝ)+ (k:ℝ)=((n-1-j:ℕ):ℝ)+1:=by
        exact_mod_cast a0
      linarith
    have ca: ((n-k:ℕ):ℝ)≤ ((n-1-j:ℕ):ℝ):=by
      have :n-k≤n-1-j:=by omega
      exact_mod_cast this
    have hdiv: ((k:ℝ)-1)* ((n-k:ℕ):ℝ)≤ (k:ℝ)* ((n-1-j:ℕ):ℝ):=by
      have ab: (0:ℝ)≤ (k:ℝ):=Nat.cast_nonneg k
      nlinarith
    have bW: (k:ℝ)-1≤ (k:ℝ)* ((n-1-j:ℕ):ℝ)/ ((n-k:ℕ):ℝ):=
      (le_div_iff₀ aa).mpr hdiv
    linarith
  have aP:0≤1- (k:ℝ)/ ((n-k:ℕ):ℝ):=by
    rw [sub_nonneg,div_le_one aa]
    have :k≤n-k:=by omega
    exact_mod_cast this
  calc
    (1- (k:ℝ)/ ((n-k:ℕ):ℝ))^k
        =∏_j∈Finset.range k,(1- (k:ℝ)/ ((n-k:ℕ):ℝ)):=by simp
    _≤∏j∈Finset.range k,((n-k-j:ℕ):ℝ)/ ((n-1-j:ℕ):ℝ):=
        Finset.prod_le_prod (fun _ _=>aP) bc
end OMA.bj
theorem ku:OMA.bg.H1:=by
  unfold OMA.bg.H1
  rw [Filter.eventually_atTop]
  refine ⟨100000,fun n hn=> ?_⟩
  let k:ℕ:=Nat.sqrt n/2
  have dL:100≤k:=by
    have h1:316≤Nat.sqrt n:=Nat.le_sqrt.mpr (by omega)
    dsimp [k];omega
  have fw: (2*k)^2≤n:=by
    have hle:2*k≤Nat.sqrt n:=by dsimp [k];omega
    calc (2*k)^2≤ (Nat.sqrt n)^2:=Nat.pow_le_pow_left hle 2
      _≤n:=by simpa [sq] using Nat.sqrt_le n
  have ct:4*k^2≤n:=by nlinarith
  have dW:2*k+1≤n:=by nlinarith
  have h8:k+3≤n:=by nlinarith
  let x:Fin n:=⟨0,by omega⟩
  let I:Finset (Fin n):=Finset.univ.filter (fun z:Fin n=>1≤z.1∧z.1≤k)
  have eB:x∉I:=by simp [x,I]
  have ei:I.card=k:=by
    have aN:I.card=(Finset.Icc 1 k).card:=by
      refine Finset.card_bij (fun z _=>z.1) ?_ ?_ ?_
      · intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨h1,h2⟩
        exact Finset.mem_Icc.mpr ⟨h1,h2⟩
      · intro hl _ ho _ h;exact Fin.ext h
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨h1,h2⟩
        refine ⟨⟨m,by omega⟩, ?_,rfl⟩
        simp [I,h1,h2]
    rw [aN,Nat.card_Icc];omega
  let a:Fin n:=⟨k+1,by omega⟩
  let b:Fin n:=⟨k+2,by omega⟩
  have hab:a≠b:=by intro h;have :=congrArg Fin.val h;dsimp [a,b] at this;omega
  have ek:a≠x:=by intro h;have :=congrArg Fin.val h;dsimp [a,x] at this;omega
  have ey:b≠x:=by intro h;have :=congrArg Fin.val h;dsimp [b,x] at this;omega
  have ej:a∉I:=by simp [a,I]
  have es:b∉I:=by simp [b,I]
  refine ⟨x,(I:Set (Fin n)), ?_⟩
  open scoped Classical in
  have cr: (Green4.extremalFamily x (I:Set (Fin n))).ncard=
      ((OMA.bj.aI x I).filter (fun p=>p∈alternatingGroup (Fin n))).card:=by
    let F:Finset (alternatingGroup (Fin n)):=
      ((OMA.bj.aI x I).filter (fun p=>p∈alternatingGroup (Fin n))).subtype
        (fun p=>p∈alternatingGroup (Fin n))
    have eb:Green4.extremalFamily x (I:Set (Fin n))=(F:Set (alternatingGroup (Fin n))):=by
      ext ⟨p,hp⟩
      simp [F,Green4.extremalFamily,OMA.bj.iR,
        Equiv.Perm.mem_alternatingGroup.mp hp]
    rw [eb,Set.ncard_coe_finset]
    refine Finset.card_bij (fun (p:alternatingGroup (Fin n)) _=>p.1) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_subtype.mp hp
    · intro p₁ _ p₂ _ h;exact Subtype.ext h
    · intro p hp
      refine ⟨⟨p,(Finset.mem_filter.mp hp).2⟩, ?_,rfl⟩
      exact Finset.mem_subtype.mpr hp
  open scoped Classical in
  have bS:2*Fintype.card (alternatingGroup (Fin n))=n.factorial:=by
    let τ:Equiv.Perm (Fin n):=Equiv.swap a b
    have af:Equiv.Perm.sign τ=-1:=Equiv.Perm.sign_swap hab
    have aN: ((Finset.univ:Finset (Equiv.Perm (Fin n))).filter
        (fun p=>p∈alternatingGroup (Fin n))).card=
        ((Finset.univ:Finset (Equiv.Perm (Fin n))).filter
        (fun p=>p∉alternatingGroup (Fin n))).card:=by
      refine Finset.card_bij (fun p _=>p*τ) ?_ ?_ ?_
      · intro p hp
        have ar:p∈alternatingGroup (Fin n):=(Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.Perm.mem_alternatingGroup] at ar⊢
        rw [map_mul,ar,af,one_mul]
        decide
      · intro p₁ _ p₂ _ h;exact mul_right_cancel h
      · intro σ hσ
        have aP:σ∉alternatingGroup (Fin n):=(Finset.mem_filter.mp hσ).2
        refine ⟨σ*τ, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Equiv.Perm.mem_alternatingGroup] at aP⊢
          rw [map_mul,af]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | dN
          · exact absurd h1 aP
          · rw [dN];decide
        · rw [mul_assoc,Equiv.swap_mul_self,mul_one]
    have h6:=Finset.card_filter_add_card_filter_not
      (s:=(Finset.univ:Finset (Equiv.Perm (Fin n))))
      (fun p=>p∈alternatingGroup (Fin n))
    have eC:Fintype.card (alternatingGroup (Fin n))=
        ((Finset.univ:Finset (Equiv.Perm (Fin n))).filter
          (fun p=>p∈alternatingGroup (Fin n))).card:=by
      rw [Fintype.card_subtype]
    have h7: (Finset.univ:Finset (Equiv.Perm (Fin n))).card=n.factorial:=by
      rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
    omega
  open scoped Classical in
  have aW:=OMA.bj.fW x I a b hab ek ey ej es
  have bP:=OMA.bj.iN dW x I eB ei
  have bW:
      ((Green4.extremalFamily x (I:Set (Fin n))).ncard:ℝ)/
        (Fintype.card (alternatingGroup (Fin n)):ℝ)=
      (k:ℝ)* (((n-k).descFactorial k:ℝ)* ((n-1-k).factorial:ℝ)/ (n.factorial:ℝ)):=by
    open scoped Classical in
    rw [cr]
    have ca: (0:ℝ)< (Fintype.card (alternatingGroup (Fin n)):ℝ):=by
      exact_mod_cast Fintype.card_pos (α:=alternatingGroup (Fin n))
    have cf: (0:ℝ)< (n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
    have h1: (2:ℝ)* (((OMA.bj.aI x I).filter (fun p=>p∈alternatingGroup (Fin n))).card:ℝ)=
        ((OMA.bj.aI x I).card:ℝ):=by exact_mod_cast aW
    have h2: (2:ℝ)* (Fintype.card (alternatingGroup (Fin n)):ℝ)=(n.factorial:ℝ):=by
      exact_mod_cast bS
    have h3: ((OMA.bj.aI x I).card:ℝ)=
        (k:ℝ)* ((n-k).descFactorial k:ℝ)* ((n-1-k).factorial:ℝ):=by
      exact_mod_cast bP
    field_simp [ca.ne',cf.ne']
    nlinarith
  rw [bW]
  have dS:=OMA.bj.jN (n:=n) (k:=k) (by omega)
  have d1:
      (k:ℝ)* ((1/ (n:ℝ))* (1- (k:ℝ)/ ((n-k:ℕ):ℝ))^k)≤
      (k:ℝ)* (((n-k).descFactorial k:ℝ)* ((n-1-k).factorial:ℝ)/ (n.factorial:ℝ)):=
    mul_le_mul_of_nonneg_left dS (Nat.cast_nonneg k)
  have an: (0:ℝ)< ((n-k:ℕ):ℝ):=by
    have :0<n-k:=by omega
    exact_mod_cast this
  have bc:-(2:ℝ)≤-((k:ℝ)/ ((n-k:ℕ):ℝ)):=by
    have h9: (k:ℝ)/ ((n-k:ℕ):ℝ)≤1:=by
      rw [div_le_one an]
      have :k≤n-k:=by omega
      exact_mod_cast this
    linarith
  have df:1- (k:ℝ)* ((k:ℝ)/ ((n-k:ℕ):ℝ))≤
      (1- (k:ℝ)/ ((n-k:ℕ):ℝ))^k:=by
    have hb:=one_add_mul_le_pow bc k
    simpa [sub_eq_add_neg,mul_neg] using hb
  have aS: (2:ℝ)/3≤1- (k:ℝ)* ((k:ℝ)/ ((n-k:ℕ):ℝ)):=by
    have h1:4* (k:ℝ)^2≤ (n:ℝ):=by exact_mod_cast ct
    have hr:4*k≤n:=by nlinarith
    have h2:3* (n:ℝ)≤4* ((n-k:ℕ):ℝ):=by
      have a0:3*n≤4* (n-k):=by omega
      exact_mod_cast a0
    have hdiv: (k:ℝ)* ((k:ℝ)/ ((n-k:ℕ):ℝ))≤1/3:=by
      rw [mul_div_assoc',div_le_iff₀ an]
      nlinarith
    linarith
  have ba:Real.sqrt (n:ℝ)/3≤ (k:ℝ):=by
    have eA: (n:ℝ)< ((Nat.sqrt n+1:ℕ):ℝ)^2:=by
      have a0:n< (Nat.sqrt n+1)^2:=by simpa [sq] using Nat.lt_succ_sqrt n
      exact_mod_cast a0
    have eD:Real.sqrt (n:ℝ)≤ (Nat.sqrt n:ℝ)+1:=by
      have hle: (n:ℝ)≤ ((Nat.sqrt n:ℝ)+1)^2:=by push_cast at eA;linarith
      calc Real.sqrt (n:ℝ)≤Real.sqrt (((Nat.sqrt n:ℝ)+1)^2):=Real.sqrt_le_sqrt hle
        _=(Nat.sqrt n:ℝ)+1:=Real.sqrt_sq (by positivity)
    have h0: (Nat.sqrt n:ℝ)≤2* (k:ℝ)+1:=by
      have a0:Nat.sqrt n≤2*k+1:=by dsimp [k];omega
      exact_mod_cast a0
    have h4: (100:ℝ)≤ (k:ℝ):=by exact_mod_cast dL
    linarith
  have aa: (0:ℝ)< (n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have d6: (2:ℝ)/9* (n:ℝ)^ (-(1:ℝ)/2)≤
      (k:ℝ)* ((1/ (n:ℝ))* (1- (k:ℝ)/ ((n-k:ℕ):ℝ))^k):=by
    have hpow: (n:ℝ)^ (-(1:ℝ)/2)=Real.sqrt (n:ℝ)/ (n:ℝ):=by
      rw [Real.sqrt_eq_rpow,show -(1:ℝ)/2=(1/2:ℝ)-1 by norm_num,
        Real.rpow_sub aa,Real.rpow_one]
    rw [hpow]
    have h1: (2:ℝ)/3≤ (1- (k:ℝ)/ ((n-k:ℕ):ℝ))^k:=aS.trans df
    have h2: (Real.sqrt (n:ℝ)/3)* ((1/ (n:ℝ))* (2/3))≤
        (k:ℝ)* ((1/ (n:ℝ))* (1- (k:ℝ)/ ((n-k:ℕ):ℝ))^k):=by
      apply mul_le_mul ba
      · exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · positivity
      · positivity
    calc (2:ℝ)/9* (Real.sqrt (n:ℝ)/ (n:ℝ))
        =(Real.sqrt (n:ℝ)/3)* ((1/ (n:ℝ))* (2/3)):=by ring
      _≤ (k:ℝ)* ((1/ (n:ℝ))* (1- (k:ℝ)/ ((n-k:ℕ):ℝ))^k):=h2
  have da: (n:ℝ)^ (-(33:ℝ)/50)≤ (2:ℝ)/9* (n:ℝ)^ (-(1:ℝ)/2):=by
    have h5: (5:ℝ)≤ (n:ℝ)^ ((4:ℝ)/25):=by
      have dc: (5:ℝ)^ (25:ℕ)≤ (n:ℝ)^ (4:ℕ):=by
        have a0: (5:ℕ)^25≤n^4:=by
          have ec: (100000:ℕ)^4≤n^4:=Nat.pow_le_pow_left hn 4
          have ea: (5:ℕ)^25≤ (100000:ℕ)^4:=by norm_num
          exact ea.trans ec
        exact_mod_cast a0
      have ab: ((5:ℝ)^ (25:ℕ))^ ((1:ℝ)/25)≤ ((n:ℝ)^ (4:ℕ))^ ((1:ℝ)/25):=
        Real.rpow_le_rpow (by positivity) dc (by norm_num)
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),←Real.rpow_natCast,
        ←Real.rpow_mul aa.le] at ab
      norm_num at ab
      exact ab
    have hmul: (n:ℝ)^ (-(33:ℝ)/50)* (n:ℝ)^ ((4:ℝ)/25)=(n:ℝ)^ (-(1:ℝ)/2):=by
      rw [←Real.rpow_add aa]
      congr 1;norm_num
    have dP:0≤ (n:ℝ)^ (-(33:ℝ)/50):=Real.rpow_nonneg aa.le _
    have hh: (n:ℝ)^ (-(33:ℝ)/50)*5≤ (n:ℝ)^ (-(1:ℝ)/2):=by
      rw [←hmul]
      exact mul_le_mul_of_nonneg_left h5 dP
    linarith
  exact da.trans (d6.trans d1)
end
section
section
section
open Filter Green4
namespace OMA.aY
def H1:Prop:=∃C:ℝ,0≤C∧∃k:ℕ,
  ∀ᶠ n:ℕ in atTop,∀S:Set (alternatingGroup (Fin n)),ProdFree S→
  (n:ℝ)^(-(33:ℝ)/50)≤ (S.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))→
  ∃ (T:Set (alternatingGroup (Fin n))) (x:Fin n) (I:Set (Fin n)),
    (T=S∨T=S.image (·⁻¹))∧
    (∀i∈I,(n:ℝ)^(-(1:ℝ)/3)≤
      ({π∈T | π.val x=i}.ncard:ℝ)/Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x))∧
    ({π∈T | π.val x∉I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
      C*Real.log n^k* (n:ℝ)^(-(2:ℝ)/3)
def H2:Prop:=∃C:ℝ,0≤C∧∃k:ℕ,
  ∀ᶠ n:ℕ in atTop,∀ (x:Fin n)
    (A B D:Set (MulAction.stabilizer (alternatingGroup (Fin n)) x)),
    (∀a∈A,∀b∈B,a*b∉D)→
    (n:ℝ)^(-(1:ℝ)/3)≤ (B.ncard:ℝ)/Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)→
    (n:ℝ)^(-(1:ℝ)/3)≤ (D.ncard:ℝ)/Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)→
    (A.ncard:ℝ)/Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)≤
      C*Real.log n^k* (n:ℝ)^(-(2:ℝ)/3)
end OMA.aY
end
section
namespace OMA.al
theorem gg {G X:Type*} [Group G] [MulAction G X]
    {S:Set G} (hS:Green4.ProdFree S) (x:X) (u v:G):
    ∃A B C:Set (MulAction.stabilizer G x),
      A.ncard={g∈S | g• (u•x)=v•x}.ncard∧
      B.ncard={g∈S | g•x=u•x}.ncard∧
      C.ncard={g∈S | g•x=v•x}.ncard∧
      ∀a∈A,∀b∈B,a*b∉C:=by
  let F (a b:G):Set (MulAction.stabilizer G x):={r | b*(r:G)*a⁻¹∈S}
  have card (a b:G): (F a b).ncard={g∈S | g• (a•x)=b•x}.ncard:=by
    apply Set.ncard_congr'
    refine ⟨fun z=> ⟨b*(z.val:G)*a⁻¹,z.property,?_⟩,
      fun g=> ⟨⟨b⁻¹*g.val*a,?_⟩,?_⟩,?_,?_⟩
    · have fix: (z.val:G)•x=x:=z.val.property
      simp only [mul_smul,inv_smul_smul,fix]
    · have hg:g.val• (a•x)=b•x:=g.property.2
      change ((b⁻¹*g.val)*a)•x=x
      rw [mul_smul,mul_smul,hg,inv_smul_smul]
    · change b*(b⁻¹*g.val*a)*a⁻¹∈S
      simpa only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using g.property.1
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      change b⁻¹*(b*(z.val:G)*a⁻¹)*a=(z.val:G)
      simp [mul_assoc]
    · intro g
      apply Subtype.ext
      change b*(b⁻¹*g.val*a)*a⁻¹=g.val
      simp [mul_assoc]
  refine ⟨F u v,F 1 u,F 1 v,card u v,by simpa only [one_smul] using card 1 u,
    by simpa only [one_smul] using card 1 v,?_⟩
  intro a ha b hb hab
  apply hS _ ha _ hb
  change v*((a:G)*(b:G))*(1:G)⁻¹∈S at hab
  simpa [mul_assoc] using hab
theorem gm {n:ℕ} (hn:3≤n)
    {S:Set (alternatingGroup (Fin n))} (hS:Green4.ProdFree S) (x i j:Fin n):
    ∃A B C:Set (MulAction.stabilizer (alternatingGroup (Fin n)) x),
      A.ncard={σ∈S | σ.val i=j}.ncard∧
      B.ncard={σ∈S | σ.val x=i}.ncard∧
      C.ncard={σ∈S | σ.val x=j}.ncard∧
      ∀a∈A,∀b∈B,a*b∉C:=by
  let :=alternatingGroup.isPretransitive_of_three_le_card (Fin n) (by simpa using hn)
  obtain ⟨u,hu⟩:=MulAction.exists_smul_eq (alternatingGroup (Fin n)) x i
  obtain ⟨v,hv⟩:=MulAction.exists_smul_eq (alternatingGroup (Fin n)) x j
  have h:=gg hS x u v
  rw [hu,hv] at h
  exact h
theorem fT {n:ℕ} (hn:3≤n) (x:Fin n):
    n*Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)=
      Fintype.card (alternatingGroup (Fin n)):=by
  classical
  let :=alternatingGroup.isPretransitive_of_three_le_card (Fin n) (by simpa using hn)
  let :=Fintype.ofFinite (MulAction.orbit (alternatingGroup (Fin n)) x)
  let :=Fintype.ofFinite (MulAction.stabilizer (alternatingGroup (Fin n)) x)
  have a0:Fintype.card (MulAction.orbit (alternatingGroup (Fin n)) x)=n:=by
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,MulAction.orbit_eq_univ,Set.ncard_univ]
    simp
  have eq:=MulAction.card_orbit_mul_card_stabilizer_eq_card_group (alternatingGroup (Fin n)) x
  rwa [a0,←Nat.card_eq_fintype_card (α:=MulAction.stabilizer (alternatingGroup (Fin n)) x)] at eq
end OMA.al
end
section
open scoped BigOperators Classical
namespace OMA.al
theorem e3 {n:ℕ}
    (S:Set (alternatingGroup (Fin n))) (I:Set (Fin n)):
    {π∈S | ¬Disjoint (I.image π.val) I}.ncard≤
      ∑i∈I.toFinset,∑j∈I.toFinset,{π∈S | π.val i=j}.ncard:=by
  classical
  let F (i j:Fin n):={π∈S | π.val i=j}
  have covered: {π∈S | ¬Disjoint (I.image π.val) I}⊆
      ⋃i∈I.toFinset,⋃j∈I.toFinset,F i j:=by
    intro π hπ
    rcases Set.not_disjoint_iff.mp hπ.2 with ⟨j,⟨i,hi,hij⟩,hj⟩
    simpa only [Set.mem_iUnion,Set.mem_toFinset,exists_prop] using
      (show ∃i∈I,∃j∈I,π∈F i j from ⟨i,hi,j,hj,hπ.1,hij⟩)
  exact (Set.ncard_le_ncard covered).trans<|
    (I.toFinset.set_ncard_biUnion_le (fun i↦⋃j∈I.toFinset,F i j)).trans<|
      Finset.sum_le_sum (fun i _↦I.toFinset.set_ncard_biUnion_le (F i))
theorem kA {n:ℕ}
    (S:Set (alternatingGroup (Fin n))) (I:Set (Fin n)) (B:ℕ)
    (bound:∀i∈I,∀j∈I,{π∈S | π.val i=j}.ncard≤B):
    {π∈S | ¬Disjoint (I.image π.val) I}.ncard≤I.ncard^2*B:=by
  classical
  refine (e3 S I).trans ?_
  calc
    _≤∑i∈I.toFinset,∑j∈I.toFinset,B:=Finset.sum_le_sum
      (fun i hi↦Finset.sum_le_sum (fun j hj↦bound i (by simpa using hi) j (by simpa using hj)))
    _=_:=by simp [Set.ncard_eq_toFinset_card',pow_two,Nat.mul_assoc]
theorem dQ {n:ℕ}
    (S:Set (alternatingGroup (Fin n))) (I:Set (Fin n)) (B:ℝ)
    (bound:∀i∈I,∀j∈I,({π∈S | π.val i=j}.ncard:ℝ)≤B):
    ({π∈S | ¬Disjoint (I.image π.val) I}.ncard:ℝ)≤ (I.ncard:ℝ)^2*B:=by
  classical
  calc
    _≤ ((∑i∈I.toFinset,∑j∈I.toFinset,{π∈S | π.val i=j}.ncard:ℕ):ℝ):=by
      exact_mod_cast e3 S I
    _=∑i∈I.toFinset,∑j∈I.toFinset,({π∈S | π.val i=j}.ncard:ℝ):=by simp
    _≤∑i∈I.toFinset,∑j∈I.toFinset,B:=Finset.sum_le_sum
      (fun i hi↦Finset.sum_le_sum (fun j hj↦bound i (by simpa using hi) j (by simpa using hj)))
    _=_:=by simp [Set.ncard_eq_toFinset_card',pow_two,mul_assoc]
theorem fR {n:ℕ}
    (S:Set (alternatingGroup (Fin n))) (J:Finset (Fin n)) (B:ℝ)
    (bound:∀i∈J,∀j∈J,((S∩ {π | π.val i=j}).ncard:ℝ)/
      Fintype.card (alternatingGroup (Fin n))≤B):
    (S.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
      ((Finset.univ.filter (fun π:alternatingGroup (Fin n)↦∀i∈J,π.val i∉J)).card:ℝ)/
        Fintype.card (alternatingGroup (Fin n))+ (J.card:ℝ)^2*B:=by
  classical
  let G:=alternatingGroup (Fin n)
  let D:ℝ:=Fintype.card G
  have hD:0<D:=by
    dsimp [D]
    exact_mod_cast Fintype.card_pos (α:=G)
  let I:Set (Fin n):=J
  let good:=Finset.univ.filter (fun π:alternatingGroup (Fin n)↦∀i∈J,π.val i∉J)
  let a0:={π∈S | ¬Disjoint (I.image π.val) I}
  have aa:S⊆ (good:Set (alternatingGroup (Fin n)))∪a0:=by
    intro π hπ
    by_cases ha:Disjoint (I.image π.val) I
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact fun i hi hj↦Set.disjoint_left.mp ha ⟨i,hi,rfl⟩ hj
    · exact Or.inr ⟨hπ,ha⟩
  have sum_le: (S.ncard:ℝ)≤good.card+ (a0.ncard:ℝ):=by
    exact_mod_cast (Set.ncard_le_ncard aa).trans (by simpa using Set.ncard_union_le (good:Set G) a0)
  have ab: (a0.ncard:ℝ)≤ (J.card:ℝ)^2* (B*D):=by
    simpa [I,a0] using dQ S I (B*D)
      (fun i hi j hj↦ (div_le_iff₀ hD).mp (bound i hi j hj))
  change (S.ncard:ℝ)/D≤ (good.card:ℝ)/D+ (J.card:ℝ)^2*B
  apply (div_le_iff₀ hD).mpr
  rw [add_mul,div_mul_cancel₀ _ hD.ne',mul_assoc]
  linarith
end OMA.al
end
section
open Filter Green4 Set
namespace OMA.al
theorem iC {G:Type*} [Group G] (S F:Set G):
    ((S.image (·⁻¹))\F).ncard=(S\F.image (·⁻¹)).ncard:=by
  have h:Function.Injective (fun g:G↦g⁻¹):=inv_injective
  have hS: (S.image (·⁻¹)).image (·⁻¹)=S:=by
    rw [Set.image_image]
    simp
  rw [←Set.ncard_image_of_injective _ h,Set.image_sdiff h,hS]
theorem jB {n:ℕ} (S:Set (alternatingGroup (Fin n))) (x:Fin n)
    (I:Set (Fin n)):
    ((S\extremalFamily x I).ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
    ({π∈S | π.val x∉I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))+
    ({π∈S | ¬Disjoint (I.image π.val) I}.ncard:ℝ)/
      Fintype.card (alternatingGroup (Fin n)):=by
  classical
  have a0:S\extremalFamily x I⊆
      {π∈S | π.val x∉I}∪ {π∈S | ¬Disjoint (I.image π.val) I}:=by
    intro g hg
    by_cases hx:g.val x∈I
    · exact Or.inr ⟨hg.1,fun h↦hg.2 ⟨hx,h⟩⟩
    · exact Or.inl ⟨hg.1,hx⟩
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Set.ncard_le_ncard a0).trans (Set.ncard_union_le _ _)
end OMA.al
end
section
namespace OMA.al
open Filter Asymptotics
private theorem gR {F:ℝ→ℝ} {a b:ℝ}
    (hF:F=o[atTop] fun x=>x^ (b-a)):
    ∀ᶠ n:ℕ in atTop,F n* (n:ℝ)^a< (n:ℝ)^b:=by
  have ab:∀ᶠ x:ℝ in atTop,0< ‖x^ (b-a)‖ :=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact norm_pos_iff.mpr (Real.rpow_pos_of_pos hx _).ne'
  have aa:∀ᶠ x:ℝ in atTop,F x*x^a<x^b:=by
    filter_upwards [hF.eventuallyLT_norm_of_eventually_pos ab,
      eventually_gt_atTop (0:ℝ)] with x hx a0
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_nonneg a0.le _)] at hx
    calc
      F x*x^a<x^(b-a)*x^a:=
        mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt hx) (Real.rpow_pos_of_pos a0 _)
      _=x^b:=by rw [←Real.rpow_add a0,sub_add_cancel]
  exact tendsto_natCast_atTop_atTop.eventually aa
theorem e7 (C D:ℝ) (k j:ℕ) {a b:ℝ} (hab:a<b):
    ∀ᶠ n:ℕ in atTop,(C*Real.log n^k+D*Real.log n^j)* (n:ℝ)^a<
      (n:ℝ)^b:=by
  have a0 (i:ℕ): (fun x:ℝ=>Real.log x^i)=o[atTop] fun x=>x^ (b-a):=by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (i:ℝ) (sub_pos.mpr hab)
  exact gR (((a0 k).const_mul_left C).add ((a0 j).const_mul_left D))
theorem c8 (C:ℝ) (k:ℕ) {a b:ℝ} (hab:a<b):
    ∀ᶠ n:ℕ in atTop,C*Real.log n^k* (n:ℝ)^a< (n:ℝ)^b:=by
  simpa only [zero_mul,add_zero] using e7 C 0 k k hab
theorem ky (C:ℝ) (k:ℕ):
    ∀ᶠ n:ℕ in atTop,2*C*Real.log n^k* (n:ℝ)^(-(2:ℝ)/3)<
      (n:ℝ)^(-(33:ℝ)/50):=
  c8 (2*C) k (by norm_num)
theorem dT (a0 aa:ℝ) (k₁ k₂:ℕ):
    ∀ᶠ n:ℕ in atTop,a0*Real.log n^k₁* (n:ℝ)^(-(2:ℝ)/3)+
      10* (n:ℝ)*Real.log n* (aa*Real.log n^k₂* (n:ℝ)^(-(5:ℝ)/3))<
      (n:ℝ)^(-(33:ℝ)/50):=by
  have bound:=e7 a0 (10*aa) k₁ (k₂+1)
    (show -(2:ℝ)/3< -(33:ℝ)/50 by norm_num)
  filter_upwards [bound,eventually_ge_atTop 1] with n hn af
  have ab: (n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have hs: (n:ℝ)^(-(5:ℝ)/3)*n=(n:ℝ)^(-(2:ℝ)/3):=by
    rw [←Real.rpow_add_one ab,show -(5:ℝ)/3+1=-(2:ℝ)/3 by norm_num]
  calc
    _=a0*Real.log n^k₁* (n:ℝ)^(-(2:ℝ)/3)+
        (10*aa*Real.log n^ (k₂+1))* ((n:ℝ)^(-(5:ℝ)/3)*n):=by rw [pow_succ];ring
    _=(a0*Real.log n^k₁+ (10*aa)*Real.log n^ (k₂+1))*
        (n:ℝ)^(-(2:ℝ)/3):=by rw [hs,add_mul]
    _<_:=hn
end OMA.al
end
section
namespace OMA.c1
open Filter
theorem gF:
    ∀ᶠ n:ℕ in atTop,∀I:Finset (Fin n),
      10* (n:ℝ)*Real.log n< (I.card:ℝ)^2→
      ∃J⊆I,2*J.card≤n∧
        10* (n:ℝ)*Real.log n≤ (J.card:ℝ)^2∧
        (J.card:ℝ)^2≤40* (n:ℝ)*Real.log n:=by
  have a0:=tendsto_natCast_atTop_atTop (R:=ℝ)
  have small:=a0.eventually<|
    (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
      (show (0:ℝ)<1/160 by norm_num)
  have af:=(Real.tendsto_log_atTop.comp a0).eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [small,af,eventually_ge_atTop 4] with n hn aa bW I hI
  have ba: (1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  change 1≤Real.log (n:ℝ) at aa
  change ‖Real.log (n:ℝ)‖ ≤1/160* ‖(n:ℝ)^(1:ℝ)‖ at hn
  rw [Real.rpow_one,Real.norm_of_nonneg (by linarith :0≤Real.log (n:ℝ)),
    Real.norm_of_nonneg (by positivity)] at hn
  let t:ℝ:=10*n*Real.log n
  have ht:1≤t:=by
    dsimp [t]
    nlinarith [mul_le_mul ba aa (by norm_num : (0:ℝ)≤1) (by positivity : (0:ℝ)≤n)]
  have hs:=Real.sq_sqrt (show 0≤t by linarith)
  have bc:=Real.sqrt_nonneg t
  have ca:1≤Real.sqrt t:=by nlinarith
  let k:=⌈Real.sqrt t⌉₊
  have aS:k≤I.card:=by
    apply Nat.ceil_le.mpr
    have cf:t< (I.card:ℝ)^2:=hI
    have bP:0≤ (I.card:ℝ):=by positivity
    nlinarith
  obtain ⟨J,aP,hJ⟩:=Finset.exists_subset_card_eq aS
  have an:Real.sqrt t≤ (k:ℝ):=Nat.le_ceil _
  have aN: (k:ℝ)≤2*Real.sqrt t:=
    (Nat.ceil_lt_add_one bc).le.trans (by linarith)
  have bS:0≤ (k:ℝ):=by positivity
  have aW:t≤ (k:ℝ)^2:=by nlinarith [sq_le_sq' (by linarith :-(k:ℝ)≤Real.sqrt t) an]
  have ab: (k:ℝ)^2≤4*t:=by
    nlinarith [sq_le_sq' (by linarith :-(2*Real.sqrt t)≤ (k:ℝ)) aN]
  have ar: (2:ℝ)*k≤n:=by
    dsimp [t] at ab
    nlinarith [mul_nonneg (show 0≤ (n:ℝ)-160*Real.log n by linarith) (Nat.cast_nonneg n)]
  refine ⟨J,aP, ?_, ?_, ?_⟩<;>rw [hJ]
  · exact_mod_cast ar
  · exact aW
  · dsimp [t] at ab;linarith
end OMA.c1
end
section
namespace OMA.c1
open scoped BigOperators Classical
open Finset Set
variable {n:ℕ}
private abbrev Alt (n:ℕ):=alternatingGroup (Fin n)
private lemma c5 (hn:2≤n):2*Fintype.card (Alt n)=n.factorial:=by
  have aa:Function.Surjective (Equiv.Perm.sign:Equiv.Perm (Fin n)→*ℤˣ):=by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1,map_one _⟩
    · refine ⟨Equiv.swap ⟨0,by omega⟩ ⟨1,by omega⟩, ?_⟩
      exact Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  have ab: (alternatingGroup (Fin n)).index=2:=by
    change (Equiv.Perm.sign:Equiv.Perm (Fin n)→*ℤˣ).ker.index=2
    rw [Subgroup.index_ker]
    have a0: (Equiv.Perm.sign:Equiv.Perm (Fin n)→*ℤˣ).range= ⊤ :=
      MonoidHom.range_eq_top.mpr aa
    rw [a0]
    simp [Nat.card_eq_fintype_card]
  have hmul:=Subgroup.card_mul_index (alternatingGroup (Fin n))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin,ab] at hmul
  dsimp only [Alt]
  omega
private lemma di (U:Finset (Fin n)) (f:Fin n→Fin n)
    (hf:Set.InjOn f (U:Set (Fin n))):
    (Finset.univ.filter fun π:Equiv.Perm (Fin n)=>∀u∈U,π u=f u).card=
      (n-U.card).factorial:=by
  classical
  let V:Finset (Fin n):=U.image f
  have ba:U.card=V.card:=(Finset.card_image_of_injOn hf).symm
  have ar: (Finset.univ\U).card=(Finset.univ\V).card:=by
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_sdiff,Finset.inter_univ,ba]
  have an:Fintype.card {x:Fin n//x∉U}=Fintype.card {y:Fin n//y∉V}:=by
    have h1:Fintype.card {x:Fin n//x∉U}=(Finset.univ\U).card:=by
      rw [←Fintype.card_coe];apply Fintype.card_congr
      exact { toFun:=fun x=> ⟨x.1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,x.2⟩⟩
              invFun:=fun x=> ⟨x.1,(Finset.mem_sdiff.mp x.2).2⟩
              left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    have h2:Fintype.card {y:Fin n//y∉V}=(Finset.univ\V).card:=by
      rw [←Fintype.card_coe];apply Fintype.card_congr
      exact { toFun:=fun x=> ⟨x.1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,x.2⟩⟩
              invFun:=fun x=> ⟨x.1,(Finset.mem_sdiff.mp x.2).2⟩
              left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    rw [h1,h2,ar]
  let aS: {x:Fin n//x∉U}≃ {y:Fin n//y∉V}:=Fintype.equivOfCardEq an
  let af: {x:Fin n//x∈U}≃ {y:Fin n//y∈V}:=
    Equiv.ofBijective (fun x=> ⟨f x.1,Finset.mem_image_of_mem f x.2⟩) ⟨
      fun a b h=>Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h)),
      fun y=>by
        obtain ⟨u,hu,heq⟩:=Finset.mem_image.mp y.2
        exact ⟨⟨u,hu⟩,Subtype.ext heq⟩⟩
  let π₀:Equiv.Perm (Fin n):=
    (Equiv.sumCompl (· ∈U)).symm.trans ((Equiv.sumCongr af aS).trans (Equiv.sumCompl (· ∈V)))
  have ab:∀u∈U,π₀ u=f u:=by
    intro u hu
    simp [π₀,Equiv.sumCompl_symm_apply_of_pos hu,af]
    rfl
  let S:=Finset.univ.filter fun π:Equiv.Perm (Fin n)=>∀u∈U,π u=f u
  let H:=Finset.univ.filter fun τ:Equiv.Perm (Fin n)=>∀u∈U,τ u=u
  have aW:S.card=H.card:=by
    refine Finset.card_bij (fun π _=>π₀⁻¹*π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ⊢
      refine ⟨Finset.mem_univ _,fun u hu=> ?_⟩
      change π₀⁻¹ (π u)=u
      rw [hπ.2 u hu,←ab u hu]
      exact Equiv.symm_apply_apply π₀ u
    · intro π₁ _ π₂ _ h;exact mul_left_cancel h
    · intro τ a0
      rw [Finset.mem_filter] at a0
      refine ⟨π₀*τ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun u hu=> ?_⟩,by simp⟩
      change π₀ (τ u)=f u
      rw [a0.2 u hu,ab u hu]
  have hH:H.card=Fintype.card (Equiv.Perm {x:Fin n//x∉U}):=by
    rw [←Finset.card_univ]
    refine Finset.card_bij (fun τ a0=>Equiv.ofBijective
        (fun x: {x:Fin n//x∉U}=> ⟨τ x.1,fun aa=>x.2 (by
          have h1:τ (τ x.1)=τ x.1:=(Finset.mem_filter.mp a0).2 (τ x.1) aa
          have h2:τ x.1=x.1:=τ.injective h1
          rwa [←h2])⟩)
        ⟨fun a b h=>Subtype.ext (τ.injective (congrArg Subtype.val h)),
         fun y=> ⟨⟨τ.symm y.1,fun aa=>y.2 (by
           have h1:τ (τ.symm y.1)=τ.symm y.1:=(Finset.mem_filter.mp a0).2 (τ.symm y.1) aa
           have h2:y.1=τ.symm y.1:=by simpa using h1
           rwa [h2])⟩,Subtype.ext (by simp)⟩⟩) ?_ ?_ ?_
    · intro _ _;exact Finset.mem_univ _
    · intro τ₁ aN τ₂ aP heq
      refine Equiv.ext fun x=> ?_
      by_cases hx:x∈U
      · rw [(Finset.mem_filter.mp aN).2 x hx,(Finset.mem_filter.mp aP).2 x hx]
      · exact congrArg (fun σ=> (σ ⟨x,hx⟩).1) heq
    · intro σ _
      let τ:Equiv.Perm (Fin n):=
        (Equiv.sumCompl (· ∈U)).symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans (Equiv.sumCompl (· ∈U)))
      refine ⟨τ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun u hu=> ?_⟩, ?_⟩
      · simp [τ,Equiv.sumCompl_symm_apply_of_pos hu]
      · ext ⟨x,hx⟩
        simp [τ]
  rw [aW,hH,Fintype.card_perm]
  have hc:Fintype.card {x:Fin n//x∉U}=n-U.card:=by
    have h1:Fintype.card {x:Fin n//x∉U}=(Finset.univ\U).card:=by
      rw [←Fintype.card_coe];apply Fintype.card_congr
      exact { toFun:=fun x=> ⟨x.1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,x.2⟩⟩
              invFun:=fun x=> ⟨x.1,(Finset.mem_sdiff.mp x.2).2⟩
              left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    rw [h1,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin]
  rw [hc]
private lemma bI (U:Finset (Fin n)) (hU:U.card+2≤n)
    (f:Fin n→Fin n) (hf:Set.InjOn f (U:Set (Fin n))):
    2* (Finset.univ.filter fun π:Alt n=>∀u∈U,π.1 u=f u).card=
      (n-U.card).factorial:=by
  classical
  let S:=Finset.univ.filter fun π:Equiv.Perm (Fin n)=>∀u∈U,π u=f u
  let ab:=S.filter fun π=>Equiv.Perm.sign π=1
  let af:=S.filter fun π=>Equiv.Perm.sign π=-1
  have hA: (Finset.univ.filter fun π:Alt n=>∀u∈U,π.1 u=f u).card=ab.card:=by
    refine Finset.card_bij (fun π _=>π.1) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hπ.2⟩,
        Equiv.Perm.mem_alternatingGroup.mp π.2⟩
    · intro π₁ _ π₂ _ h;exact Subtype.ext h
    · intro π hπ
      obtain ⟨aa,a0⟩:=Finset.mem_filter.mp hπ
      exact ⟨⟨π,Equiv.Perm.mem_alternatingGroup.mpr a0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp aa).2⟩,rfl⟩
  have aW:2≤ (Finset.univ\U).card:=by
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin];omega
  obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega :1< (Finset.univ\U).card)
  have aP:a∉U:=(Finset.mem_sdiff.mp ha).2
  have aS:b∉U:=(Finset.mem_sdiff.mp hb).2
  let t:Equiv.Perm (Fin n):=Equiv.swap a b
  have aN:Equiv.Perm.sign t=-1:=Equiv.Perm.sign_swap hab
  have ba:ab.card=af.card:=by
    refine Finset.card_bij (fun π _=>π*t) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨aa,a0⟩:=Finset.mem_filter.mp hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun u hu=> ?_⟩, ?_⟩
      · change π (t u)=f u
        have an:u≠a:=fun h=>aP (h▸hu)
        have ar:u≠b:=fun h=>aS (h▸hu)
        rw [Equiv.swap_apply_of_ne_of_ne an ar]
        exact (Finset.mem_filter.mp aa).2 u hu
      · rw [map_mul,a0,aN,one_mul]
    · intro π₁ _ π₂ _ h;exact mul_right_cancel h
    · intro π hπ
      obtain ⟨aa,a0⟩:=Finset.mem_filter.mp hπ
      refine ⟨π*t,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun u hu=> ?_⟩, ?_⟩, ?_⟩
      · change π (t u)=f u
        have an:u≠a:=fun h=>aP (h▸hu)
        have ar:u≠b:=fun h=>aS (h▸hu)
        rw [Equiv.swap_apply_of_ne_of_ne an ar]
        exact (Finset.mem_filter.mp aa).2 u hu
      · rw [map_mul,a0,aN];decide
      · simp [mul_assoc,t]
  have bc:ab.card+af.card=S.card:=by
    rw [←Finset.card_union_of_disjoint]
    · congr 1;ext π
      simp only [ab,af,Finset.mem_union,Finset.mem_filter]
      constructor
      · rintro (⟨h,_⟩ | ⟨h,_⟩)<;>exact h
      · intro h
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
        · exact Or.inl ⟨h,hs⟩
        · exact Or.inr ⟨h,hs⟩
    · rw [Finset.disjoint_filter];intro π _ h1 h2;rw [h1] at h2;exact absurd h2 (by decide)
  rw [hA]
  have hS:S.card=(n-U.card).factorial:=di U f hf
  omega
private lemma c6 (U A B:Finset (Fin n)) (aP:Disjoint U A)
    (dc:U.card+A.card+2≤n) (f:Fin n→Fin n) (hf:Set.InjOn f (U:Set (Fin n))):
    2* (Finset.univ.filter fun π:Alt n=> (∀u∈U,π.1 u=f u)∧∀a∈A,π.1 a∉B).card=
      ((Finset.univ\ (U.image f∪B)).card.descFactorial A.card)* (n-U.card-A.card).factorial:=by
  classical
  induction A using Finset.induction_on generalizing U f with
  | empty=>
    simp only [Finset.notMem_empty,false_implies,implies_true,and_true,Finset.card_empty,
      Nat.descFactorial_zero,one_mul,Nat.sub_zero]
    exact bI U (by simpa using dc) f hf
  | @insert a A' haA ih=>
    have af:a∉U:=fun h=>Finset.disjoint_left.mp aP h (Finset.mem_insert_self a A')
    have bS:Disjoint (insert a U) A':=by
      rw [Finset.disjoint_insert_left]
      exact ⟨haA,Disjoint.mono_right (Finset.subset_insert a A') aP⟩
    have aS: (insert a U).card=U.card+1:=Finset.card_insert_of_notMem af
    have aW: (insert a A').card=A'.card+1:=Finset.card_insert_of_notMem haA
    let R:=Finset.univ\ (U.image f∪B)
    let S:=Finset.univ.filter fun π:Alt n=> (∀u∈U,π.1 u=f u)∧∀x∈insert a A',π.1 x∉B
    have ca:S=R.biUnion fun y=>
        Finset.univ.filter fun π:Alt n=>
          (∀u∈insert a U,π.1 u=Function.update f a y u)∧∀x∈A',π.1 x∉B:=by
      ext π
      simp only [S,R,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_sdiff,Finset.mem_union,Finset.mem_image,not_or]
      constructor
      · rintro ⟨hU,hA⟩
        refine ⟨π.1 a,⟨?_,hA a (Finset.mem_insert_self a A')⟩, ?_,fun x hx=>hA x (Finset.mem_insert_of_mem hx)⟩
        · rintro ⟨u,hu,heq⟩
          have :π.1 u=π.1 a:=(hU u hu).trans heq
          exact af (π.1.injective this▸hu)
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | aa
          · simp
          · have a0:u≠a:=fun h=>af (h▸aa)
            rw [Function.update_of_ne a0];exact hU u aa
      · rintro ⟨y,⟨dS,dP⟩,hU,hA⟩
        have ct:π.1 a=y:=by simpa using hU a (Finset.mem_insert_self a U)
        refine ⟨fun u hu=> ?_,fun x hx=> ?_⟩
        · have :=hU u (Finset.mem_insert_of_mem hu)
          have a0:u≠a:=fun h=>af (h▸hu)
          rwa [Function.update_of_ne a0] at this
        · rcases Finset.mem_insert.mp hx with rfl | dL
          · rwa [ct]
          · exact hA x dL
    have bc: (R:Set (Fin n)).PairwiseDisjoint fun y=>
        Finset.univ.filter fun π:Alt n=>
          (∀u∈insert a U,π.1 u=Function.update f a y u)∧∀x∈A',π.1 x∉B:=by
      intro d1 _ d6 _ df
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      have e1:π.1 a=d1:=by simpa using (Finset.mem_filter.mp h1).2.1 a (Finset.mem_insert_self a U)
      have e2:π.1 a=d6:=by simpa using (Finset.mem_filter.mp h2).2.1 a (Finset.mem_insert_self a U)
      exact df (e1.symm.trans e2)
    have ba:2*S.card=∑y∈R,2* (Finset.univ.filter fun π:Alt n=>
        (∀u∈insert a U,π.1 u=Function.update f a y u)∧∀x∈A',π.1 x∉B).card:=by
      rw [ca,Finset.card_biUnion bc,Finset.mul_sum]
    rw [ba]
    have cf:∀y∈R,2* (Finset.univ.filter fun π:Alt n=>
        (∀u∈insert a U,π.1 u=Function.update f a y u)∧∀x∈A',π.1 x∉B).card=
        ((R.card-1).descFactorial A'.card)* (n-U.card- (A'.card+1)).factorial:=by
      intro y hy
      have aN:y∉U.image f:=fun h=> (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left B h)
      have dN:y∉B:=fun h=> (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right (U.image f) h)
      have bW:Set.InjOn (Function.update f a y) ((insert a U:Finset (Fin n)):Set (Fin n)):=by
        intro u hu v hv an
        simp only [Finset.coe_insert,Set.mem_insert_iff] at hu hv
        by_cases a0:u=a
        · by_cases ab:v=a
          · exact a0.trans ab.symm
          · have ar:v∈U:=hv.resolve_left ab
            rw [a0,Function.update_self,Function.update_of_ne ab] at an
            exact absurd (an▸Finset.mem_image_of_mem f ar) aN
        · have aa:u∈U:=hu.resolve_left a0
          by_cases ab:v=a
          · rw [ab,Function.update_self,Function.update_of_ne a0] at an
            exact absurd (an.symm▸Finset.mem_image_of_mem f aa) aN
          · have ar:v∈U:=hv.resolve_left ab
            rw [Function.update_of_ne a0,Function.update_of_ne ab] at an
            exact hf aa ar an
      have hrec:=ih (insert a U) bS (by omega) (Function.update f a y) bW
      have bP: (insert a U).image (Function.update f a y)=insert y (U.image f):=by
        ext z
        simp only [Finset.mem_image,Finset.mem_insert]
        constructor
        · rintro ⟨u,hu,rfl⟩
          rcases hu with rfl | aa
          · exact Or.inl (by simp)
          · have a0:u≠a:=fun h=>af (h▸aa)
            exact Or.inr ⟨u,aa,by rw [Function.update_of_ne a0]⟩
        · intro hz
          rcases hz with rfl | ⟨u,aa,rfl⟩
          · exact ⟨a,Or.inl rfl,by simp⟩
          · have a0:u≠a:=fun h=>af (h▸aa)
            exact ⟨u,Or.inr aa,by rw [Function.update_of_ne a0]⟩
      have da:Finset.univ\ ((insert a U).image (Function.update f a y)∪B)=R.erase y:=by
        ext z
        simp only [R,bP,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,
          Finset.mem_insert,Finset.mem_erase,not_or]
        tauto
      rw [hrec,da,Finset.card_erase_of_mem hy,aS,show n- (U.card+1)-A'.card=n-U.card- (A'.card+1) by omega]
    rw [Finset.sum_congr rfl cf,Finset.sum_const,smul_eq_mul,aW,←mul_assoc]
    congr 1
    rcases Nat.eq_zero_or_pos R.card with h0 | cr
    · rw [h0];simp
    · obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero cr.ne'
      rw [hm];simp only [Nat.succ_sub_one,Nat.succ_descFactorial_succ]
private lemma cW {m k r:ℕ} (hm:0< m) (aS:k+r≤ m):
    ((m-k).descFactorial r:ℝ)/ (m.descFactorial r:ℝ)≤
      Real.exp (-(k:ℝ)* (r:ℝ)/ (m:ℝ)):=by
  have ab:∀j,j≤r→
      ((m-k).descFactorial j:ℝ)/ (m.descFactorial j:ℝ)≤
        Real.exp (-(k:ℝ)* (j:ℝ)/ (m:ℝ)):=by
    intro j hj
    induction j with
    | zero=>simp
    | succ j ih=>
      have ar:=ih (by omega)
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]
      have a0: (0:ℝ)< ((m-j:ℕ):ℝ):=by
        have :0< m-j:=by omega
        exact_mod_cast this
      have af: ((m-k-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ)≤Real.exp (-(k:ℝ)/ (m:ℝ)):=by
        have an: ((m-k-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ)=1- (k:ℝ)/ ((m-j:ℕ):ℝ):=by
          have :m-k-j+k=m-j:=by omega
          have hR: ((m-k-j:ℕ):ℝ)+ (k:ℝ)=((m-j:ℕ):ℝ):=by exact_mod_cast this
          field_simp;linarith
        rw [an]
        have aN: ((m-j:ℕ):ℝ)≤ (m:ℝ):=by exact_mod_cast Nat.sub_le m j
        have hdiv: (k:ℝ)/ (m:ℝ)≤ (k:ℝ)/ ((m-j:ℕ):ℝ):=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) a0 aN
        have aP:1- (k:ℝ)/ (m:ℝ)≤Real.exp (-(k:ℝ)/ (m:ℝ)):=by
          rw [neg_div]
          linarith [Real.add_one_le_exp (-((k:ℝ)/ (m:ℝ)))]
        linarith
      have aa:Real.exp (-(k:ℝ)* ((j+1:ℕ):ℝ)/ (m:ℝ))=
          Real.exp (-(k:ℝ)/ (m:ℝ))*Real.exp (-(k:ℝ)* (j:ℝ)/ (m:ℝ)):=by
        rw [←Real.exp_add];congr 1;push_cast;ring
      rw [aa]
      exact mul_le_mul af ar (by positivity) (Real.exp_nonneg _)
  exact ab r le_rfl
theorem ia (hn:4≤n) (J:Finset (Fin n)) (hJ:2*J.card≤n):
    ((Finset.univ.filter fun π:alternatingGroup (Fin n)=>∀a∈J,π.1 a∉J).card:ℝ)/
        (Fintype.card (alternatingGroup (Fin n)):ℝ)=
      ((n-J.card).descFactorial J.card:ℝ)/ (n.descFactorial J.card:ℝ):=by
  classical
  let S:=Finset.univ.filter fun π:Alt n=>∀a∈J,π.1 a∉J
  have hc:=c6 (∅ :Finset (Fin n)) J J (by simp)
    (by simp;omega) id (by simp)
  have count:2*S.card=(n-J.card).descFactorial J.card*(n-J.card).factorial:=by
    simpa [S,Finset.card_sdiff] using hc
  have fac:n.factorial=n.descFactorial J.card*(n-J.card).factorial:=by
    rw [mul_comm,Nat.factorial_mul_descFactorial (by omega)]
  have alt:2*Fintype.card (Alt n)=n.descFactorial J.card*(n-J.card).factorial:=(c5 (by omega)).trans fac
  have a0: (2:ℝ)*S.card=((n-J.card).descFactorial J.card:ℝ)*((n-J.card).factorial:ℝ):=by
    exact_mod_cast count
  have aa: (2:ℝ)*(Fintype.card (Alt n):ℝ)=(n.descFactorial J.card:ℝ)*((n-J.card).factorial:ℝ):=by
    exact_mod_cast alt
  have pos: (((n-J.card).factorial:ℕ):ℝ)≠0:=by exact_mod_cast (Nat.factorial_pos (n-J.card)).ne'
  change (S.card:ℝ)/(Fintype.card (Alt n):ℝ)=_
  calc
    _=((2:ℝ)*S.card)/(2*(Fintype.card (Alt n):ℝ)):=
      (mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)).symm
    _=_:=by rw [a0,aa,mul_div_mul_right _ _ pos]
theorem jU (hn:4≤n) (J:Finset (Fin n)) (hJ:2*J.card≤n):
    ((Finset.univ.filter fun π:alternatingGroup (Fin n)=>∀a∈J,π.1 a∉J).card:ℝ)/
        (Fintype.card (alternatingGroup (Fin n)):ℝ)≤Real.exp (-((J.card:ℝ)^2)/(n:ℝ)):=by
  rw [ia hn J hJ]
  simpa only [sq,neg_mul] using cW (k:=J.card) (r:=J.card) (m:=n)
    (by omega) (by omega)
end OMA.c1
end
section
namespace OMA.c1
open Filter
theorem km:
    ∀ᶠ n:ℕ in atTop,∀ (S:Set (alternatingGroup (Fin n))) (I:Finset (Fin n)) (B:ℝ),
      0≤B→
      (∀i∈I,∀j∈I,((S∩ {π | π.val i=j}).ncard:ℝ)/
        Fintype.card (alternatingGroup (Fin n))≤B)→
      (n:ℝ)^(-10:ℝ)+40*n*Real.log n*B<
        (S.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))→
      (I.card:ℝ)^2≤10*n*Real.log n:=by
  filter_upwards [gF,eventually_ge_atTop 4] with n trunc hn S I B hB an aN
  by_contra! hI
  obtain ⟨J,aa,ar,aW,aS⟩:=trunc I hI
  have a0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have ab:=jU hn J ar
  have aP:Real.exp (-((J.card:ℝ)^2)/(n:ℝ))≤ (n:ℝ)^(-10:ℝ):=by
    rw [Real.rpow_def_of_pos a0]
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ a0).mpr
    linarith
  have af:=OMA.al.fR S J B
    (fun i hi j hj↦an i (aa hi) j (aa hj))
  exact (not_lt_of_ge (af.trans<| add_le_add (ab.trans aP)
    (mul_le_mul_of_nonneg_right aS hB))) aN
theorem j0 (C:ℝ) (d:ℕ):
    ∀ᶠ n:ℕ in atTop,(n:ℝ)^(-10:ℝ)+
      40*n*Real.log n*(C*Real.log n^d*(n:ℝ)^(-(5:ℝ)/3))<
      (n:ℝ)^(-(33:ℝ)/50):=by
  have h:=OMA.al.dT 1 (4*C) 0 d
  filter_upwards [h,eventually_ge_atTop 1] with n hh hn
  simp only [pow_zero,mul_one,one_mul] at hh
  have hr:=Real.rpow_le_rpow_of_exponent_le (show 1≤ (n:ℝ) by exact_mod_cast hn)
    (show (-10:ℝ)≤-(2:ℝ)/3 by norm_num)
  linarith
theorem gl (C:ℝ) (d:ℕ) (hC:0≤C):
    ∀ᶠ n:ℕ in atTop,∀ (S:Set (alternatingGroup (Fin n))) (I:Finset (Fin n)),
      (∀i∈I,∀j∈I,((S∩ {π | π.val i=j}).ncard:ℝ)/
        Fintype.card (alternatingGroup (Fin n))≤
        C*Real.log n^d*(n:ℝ)^(-(5:ℝ)/3))→
      (n:ℝ)^(-(33:ℝ)/50)≤ (S.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))→
      (I.card:ℝ)^2≤10*n*Real.log n:=by
  filter_upwards [j0 C d,km,eventually_ge_atTop 1] with n hb hc hn S I hf hS
  have a0:=Real.log_nonneg (show 1≤ (n:ℝ) by exact_mod_cast hn)
  exact hc S I _ (by positivity) hf (hb.trans_le hS)
end OMA.c1
end
section
namespace OMA.al
theorem dU {n:ℕ} (hn:3≤n) (x:Fin n) (v:ℝ):
    v/Fintype.card (alternatingGroup (Fin n))=
      (v/Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x))/n:=by
  rw [←fT hn x,Nat.cast_mul,div_div,mul_comm]
end OMA.al
end
section
open Green4
namespace OMA.al
theorem ji {n:ℕ} (hn:3≤n) (D:ℝ) (k:ℕ)
    (mix:∀ (x:Fin n) (A B E:Set (MulAction.stabilizer (alternatingGroup (Fin n)) x)),
      (∀a∈A,∀b∈B,a*b∉E)→
      (n:ℝ)^(-(1:ℝ)/3)≤ (B.ncard:ℝ)/Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)→
      (n:ℝ)^(-(1:ℝ)/3)≤ (E.ncard:ℝ)/Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)→
      (A.ncard:ℝ)/Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)≤
        D*Real.log n^k* (n:ℝ)^(-(2:ℝ)/3))
    (S:Set (alternatingGroup (Fin n))) (hS:ProdFree S) (x:Fin n) (I:Set (Fin n))
    (a0:∀i∈I,(n:ℝ)^(-(1:ℝ)/3)≤
      ({π∈S | π.val x=i}.ncard:ℝ)/Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)):
    ∀i∈I,∀j∈I,({π∈S | π.val i=j}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
      D*Real.log n^k* (n:ℝ)^(-(5:ℝ)/3):=by
  intro i hi j hj
  obtain ⟨A,B,E,hA,hB,hE,free⟩:=gm hn hS x i j
  have h:=mix x A B E free (hB.symm▸a0 i hi) (hE.symm▸a0 j hj)
  rw [hA] at h
  rw [dU hn x]
  have aa: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  apply (div_le_iff₀ aa).mpr
  calc
    _≤_:=h
    _=_:=by
      rw [mul_assoc (D*Real.log n^k),←Real.rpow_add_one aa.ne',
        show -(5:ℝ)/3+1=-(2:ℝ)/3 by norm_num]
theorem g3 {n:ℕ} (S:Set (alternatingGroup (Fin n))) (I:Set (Fin n))
    (B:ℝ) (cells:∀i∈I,∀j∈I,({π∈S | π.val i=j}.ncard:ℝ)/
      Fintype.card (alternatingGroup (Fin n))≤B):
    ({π∈S | ¬Disjoint (I.image π.val) I}.ncard:ℝ)/
      Fintype.card (alternatingGroup (Fin n))≤ (I.ncard:ℝ)^2*B:=by
  have pos: (0:ℝ)<Fintype.card (alternatingGroup (Fin n)):=by positivity
  apply (div_le_iff₀ pos).mpr
  rw [mul_assoc]
  exact dQ S I _ (fun i hi j hj↦ (div_le_iff₀ pos).mp (cells i hi j hj))
end OMA.al
end
section
open Filter Green4
namespace OMA.aY
open OMA.al
theorem main:H1→H2→OMA.bg.H2:=by
  rintro ⟨C,_,k,star⟩ ⟨D,hD,j,af⟩
  filter_upwards [star,af,c1.gl D j hD,
    dT C D k j,eventually_ge_atTop 3] with n ar hm aP aS hn
  intro S free aa
  obtain ⟨T,x,I,orientation,an,ab⟩:=ar S free aa
  have hT:ProdFree T:=by
    rcases orientation with rfl | rfl
    · exact free
    · exact OMA.bg.cz free
  have card:T.ncard=S.ncard:=by
    rcases orientation with rfl | rfl
    · rfl
    · exact Set.ncard_image_of_injective _ inv_injective
  have cells:=ji hn D j hm T hT x I an
  classical
  have aW: (I.ncard:ℝ)^2≤10*n*Real.log n:=by
    rw [Set.ncard_eq_toFinset_card']
    exact aP T I.toFinset (fun i hi l hl↦cells i (by simpa using hi) l (by simpa using hl))
      (card.symm▸aa)
  have ba:=Real.log_nonneg (show 1≤ (n:ℝ) by exact_mod_cast (show 1≤n by omega))
  have aN:0≤D*Real.log n^j* (n:ℝ)^(-(5:ℝ)/3):=by positivity
  have a0:=(jB T x I).trans_lt<|
    (add_le_add ab ((g3 T I _ cells).trans
      (mul_le_mul_of_nonneg_right aW aN))).trans_lt aS
  refine ⟨x,I,?_⟩
  rcases orientation with rfl | rfl
  · exact Or.inl a0
  · exact Or.inr (by rwa [iC] at a0)
end OMA.aY
end
end
section
section
section
open Filter
namespace OMA.al
theorem gY {t α β γ M:ℝ}
    (ht:0≤t) (a0:0≤α) (hb:t≤β) (hc:t≤γ)
    (aa:M<t*t) (mix:min (α*β) (min (β*γ) (γ*α))≤M):
    α*t≤M:=by
  simp only [min_le_iff] at mix
  rcases mix with h | h | h
  · exact (mul_le_mul_of_nonneg_left hb a0).trans h
  · exact False.elim ((not_le_of_gt aa)
      ((mul_le_mul hb hc ht (ht.trans hb)).trans h))
  · rw [mul_comm γ α] at h
    exact (mul_le_mul_of_nonneg_left hc a0).trans h
theorem fD (C:ℝ) (k:ℕ):
    ∀ᶠ n:ℕ in atTop,∀α β γ:ℝ,0≤α→
      (n:ℝ)^(-(1:ℝ)/3)≤β→ (n:ℝ)^(-(1:ℝ)/3)≤γ→
      min (α*β) (min (β*γ) (γ*α))≤C*Real.log n^k* (n:ℝ)^(-1:ℝ)→
      α≤C*Real.log n^k* (n:ℝ)^(-(2:ℝ)/3):=by
  have small:=c8 C k
    (show (-1:ℝ)< -(2:ℝ)/3 by norm_num)
  filter_upwards [small,eventually_ge_atTop 1] with n aa hn α β γ ab hb hc mix
  have a0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  let t:=(n:ℝ)^(-(1:ℝ)/3)
  have ht:0<t:=Real.rpow_pos_of_pos a0 _
  have tt:t*t=(n:ℝ)^(-(2:ℝ)/3):=by
    dsimp [t]
    rw [←Real.rpow_add a0,show -(1:ℝ)/3+-(1:ℝ)/3=-(2:ℝ)/3 by norm_num]
  have weight: (C*Real.log n^k* (n:ℝ)^(-(2:ℝ)/3))*t=
      C*Real.log n^k* (n:ℝ)^(-1:ℝ):=by
    dsimp [t]
    rw [mul_assoc,←Real.rpow_add a0,
      show -(2:ℝ)/3+-(1:ℝ)/3=-1 by norm_num]
  apply le_of_mul_le_mul_right _ ht
  rw [weight]
  exact gY ht.le ab hb hc (tt.symm▸aa) mix
end OMA.al
namespace OMA.b4
theorem gk {m L a b c:ℝ} (hm:0< m)
    (ab: (2*L)^4≤ m) (ha:0≤a) (hb:0≤b) (hc:0≤c)
    (hab:1/m≤a*b) (a0:1/m≤b*c) (aa:1/m≤c*a):
    L/m*Real.sqrt (a*b*c)≤a*b*c/2:=by
  have h₁:=(div_le_iff₀ hm).mp hab
  have h₂:=(div_le_iff₀ hm).mp a0
  have h₃:=(div_le_iff₀ hm).mp aa
  have hmul:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) h₃
  have hp:0≤a*b*c:=by positivity
  have af: (Real.sqrt (a*b*c))^4=(a*b*c)^2:=by
    rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt hp]
  have hd:m≤ (m*Real.sqrt (a*b*c))^4:=calc
    m=m*1:=by ring
    _≤ m* ((a*b*m)*(b*c*m)*(c*a*m)):=mul_le_mul_of_nonneg_left hmul hm.le
    _=_:=by rw [mul_pow,af];ring
  have hr:2*L≤ m*Real.sqrt (a*b*c):=
    le_of_pow_le_pow_left₀ (by decide :4≠0) (by positivity) (ab.trans hd)
  have hlast:2*L*Real.sqrt (a*b*c)≤ m*(a*b*c):=calc
    _≤ m*Real.sqrt (a*b*c)*Real.sqrt (a*b*c):=
      mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)
    _=_:=by rw [mul_assoc,←sq,Real.sq_sqrt hp]
  rw [div_mul_eq_mul_div,div_le_iff₀ hm]
  linarith only [hlast]
theorem fB (L:ℝ):
    ∀ᶠ m:ℕ in atTop,∀a b c:ℝ,0≤a→0≤b→0≤c→
      1/(m:ℝ)≤a*b→1/(m:ℝ)≤b*c→1/(m:ℝ)≤c*a→
      L/m*Real.sqrt (a*b*c)≤a*b*c/2:=by
  have h:=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop ((2*L)^4))
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with m hL hm
  have a0: (0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
  exact fun _ _ _↦gk a0 hL
theorem cX:∀ᶠ m:ℕ in atTop,1≤Real.log (m:ℝ):=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))
theorem el (C:ℝ) (k:ℕ):
    ∀ᶠ m:ℕ in atTop,1/(m:ℝ)≤ max 1 C*Real.log (m:ℝ)^k/m:=by
  filter_upwards [cX] with m a0
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ a0)
end OMA.b4
namespace OMA.b2
def H1:Prop:=∃L:ℝ,0≤L∧∀ᶠ m:ℕ in atTop,
  ∀A B D:Set (alternatingGroup (Fin m)),
    let μ (S:Set (alternatingGroup (Fin m))):ℝ:=(S.ncard:ℝ)/m.factorial
    let coeff (S:Set (alternatingGroup (Fin m))) (i j:Fin m):ℝ:=
      ((m:ℝ)-1)/m* ((({g∈S | g.val i=j}.ncard:ℕ):ℝ)/ (m-1).factorial-μ S)
    let trace:=(∑i:Fin m,∑j:Fin m,∑l:Fin m,
      coeff B i l*coeff A l j*coeff D i j)/ ((m:ℝ)-1)^2
    let probability:=(({p:alternatingGroup (Fin m)×alternatingGroup (Fin m) |
      p.1∈A∧p.2∈B∧p.1*p.2∈D}.ncard:ℕ):ℝ)/ (m.factorial:ℝ)^2
    |probability-2*(μ A*μ B*μ D)-2*trace| ≤L/m*Real.sqrt (μ A*μ B*μ D)
def H2:Prop:=∃C:ℝ,0≤C∧∃k:ℕ,∀ᶠ m:ℕ in atTop,
  ∀A B D:Set (alternatingGroup (Fin m)),
    let μ (S:Set (alternatingGroup (Fin m))):ℝ:=(S.ncard:ℝ)/m.factorial
    let coeff (S:Set (alternatingGroup (Fin m))) (i j:Fin m):ℝ:=
      ((m:ℝ)-1)/m* ((({g∈S | g.val i=j}.ncard:ℕ):ℝ)/ (m-1).factorial-μ S)
    let trace:=(∑i:Fin m,∑j:Fin m,∑l:Fin m,
      coeff B i l*coeff A l j*coeff D i j)/ ((m:ℝ)-1)^2
    C*Real.log m^k/m< min (μ A*μ B) (min (μ B*μ D) (μ D*μ A))→
      -(μ A*μ B*μ D)/4≤trace
theorem jQ {m:ℕ} (x:Fin (m+1)):
    Nonempty (MulAction.stabilizer (alternatingGroup (Fin (m+1))) x≃*alternatingGroup (Fin m)):=by
  classical
  let s:Finset (Fin (m+1)):=Finset.univ.erase x
  let e:Fin m≃s:=(finSuccAboveEquiv x).trans (Equiv.subtypeEquivRight (fun y↦by
    simp [s]))
  have range_eq: (alternatingGroup.ofSubtype s).range=
      MulAction.stabilizer (alternatingGroup (Fin (m+1))) x:=by
    ext g
    rw [alternatingGroup.mem_range_ofSubtype_iff,MulAction.mem_stabilizer_iff]
    change (g:Equiv.Perm _).support⊆s↔ (g:Equiv.Perm _) x=x
    constructor
    · intro h
      apply Equiv.Perm.notMem_support.mp
      intro hx
      exact Finset.notMem_erase x _ (h hx)
    · intro h y hy
      simp only [s,Finset.mem_erase,Finset.mem_univ,and_true]
      rintro rfl
      exact Equiv.Perm.mem_support.mp hy h
  exact ⟨((e.altCongrHom.trans (MonoidHom.ofInjective alternatingGroup.ofSubtype_injective)).trans
    (MulEquiv.subgroupCongr range_eq)).symm⟩
theorem iJ {G H:Type*} [Group G] [Group H] (e:G≃*H)
    (A B D:Set G) (h:∀a∈A,∀b∈B,a*b∉D):
    ∀a∈e '' A,∀b∈e '' B,a*b∉e '' D:=by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ⟨d,hd,eq⟩
  rw [←e.map_mul] at eq
  exact h a ha b hb (e.injective eq▸hd)
theorem kl {C:ℝ} (hC:0≤C) (k m:ℕ) (hm:2≤ m):
    4* (C*Real.log m^k/m)≤
      (8*C)*Real.log (m+1:ℕ)^k* ((m+1:ℕ):ℝ)^(-1:ℝ):=by
  push_cast
  rw [Real.rpow_neg_one,←div_eq_mul_inv]
  have ab: (2:ℝ)≤ m:=by exact_mod_cast hm
  have a0:0≤Real.log m:=Real.log_nonneg (by linarith)
  have hpow:Real.log m^k≤Real.log ((m:ℝ)+1)^k:=
    pow_le_pow_left₀ a0 (Real.log_le_log (by linarith) (by linarith)) k
  have hmul:=mul_le_mul_of_nonneg_left hpow hC
  have aa:0≤C*Real.log m^k:=mul_nonneg hC (pow_nonneg a0 _)
  rw [mul_div_assoc' 4,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [mul_nonneg aa (show 0≤ (m:ℝ)-1 by linarith),
    mul_le_mul_of_nonneg_right hmul (show 0≤ (m:ℝ) by linarith)]
theorem main:H1→H2→OMA.aY.H2:=by
  classical
  let a1 {m:ℕ} (A:Set (alternatingGroup (Fin m))):ℝ:=
    (A.ncard:ℝ)/m.factorial
  let af:Prop:=∃C:ℝ,0≤C∧∃k:ℕ,∀ᶠ m:ℕ in atTop,
    ∀A B D:Set (alternatingGroup (Fin m)),(∀a∈A,∀b∈B,a*b∉D)→
      min (a1 A*a1 B)
        (min (a1 B*a1 D) (a1 D*a1 A))≤
        C*Real.log m^k/m
  let density {G:Type} (A:Set G):ℝ:=(A.ncard:ℝ)/Nat.card G
  let b9 {m:ℕ} (A B D:Set (alternatingGroup (Fin m))):ℝ:=
    (({p:alternatingGroup (Fin m)×alternatingGroup (Fin m) |
      p.1∈A∧p.2∈B∧p.1*p.2∈D}.ncard:ℕ):ℝ)/ (m.factorial:ℝ)^2
  let ah {m:ℕ} (A:Set (alternatingGroup (Fin m)))
      (i j:Fin m):ℝ:=
    ((m:ℝ)-1)/m* ((({g∈A | g.val i=j}.ncard:ℕ):ℝ)/ (m-1).factorial-a1 A)
  let aU {m:ℕ} (A B D:Set (alternatingGroup (Fin m))):ℝ:=
    (∑i:Fin m,∑j:Fin m,∑l:Fin m,
        ah B i l*ah A l j*ah D i j)/ ((m:ℝ)-1)^2
  have aa {m:ℕ} (hm:2≤ m) {G:Type} [Group G]
      (e:G≃*alternatingGroup (Fin m)) (A:Set G):
      density A=2*a1 (e '' A):=by
    letI:Nontrivial (Fin m):=Fin.nontrivial_iff_two_le.mpr hm
    have bP:2*Nat.card G=m.factorial:=by
      rw [Nat.card_congr e.toEquiv]
      simpa only [Nat.card_perm,Nat.card_fin] using (two_mul_nat_card_alternatingGroup (α:=Fin m))
    have hc: (2:ℝ)*Nat.card G=m.factorial:=by exact_mod_cast bP
    have ca: (0:ℝ)< m.factorial:=by exact_mod_cast m.factorial_pos
    have hg: (0:ℝ)<Nat.card G:=by linarith
    simp only [density,a1,Set.ncard_image_of_injective _ e.injective]
    field_simp [ne_of_gt hg,ne_of_gt ca]
    nlinarith only [congrArg (fun z:ℝ=> (A.ncard:ℝ)*z) hc]
  have aP {C:ℝ} (hC:0≤C) {k m:ℕ} (hm:2≤ m)
      (bc:∀A B D:Set (alternatingGroup (Fin m)),(∀a∈A,∀b∈B,a*b∉D)→
        min (a1 A*a1 B) (min (a1 B*a1 D) (a1 D*a1 A))
          ≤C*Real.log m^k/m)
      {G:Type} [Group G] (e:G≃*alternatingGroup (Fin m)) (A B D:Set G)
      (hp:∀a∈A,∀b∈B,a*b∉D):
      min (density A*density B) (min (density B*density D) (density D*density A))≤
        (8*C)*Real.log (m+1:ℕ)^k* ((m+1:ℕ):ℝ)^(-1:ℝ):=by
    have mix:=bc _ _ _ (iJ e A B D hp)
    rw [aa hm e A,aa hm e B,aa hm e D]
    apply le_trans _ (kl hC k m hm)
    simp only [min_le_iff] at mix⊢
    rcases mix with h | h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (Or.inl (by linarith only [h]))
    · exact Or.inr (Or.inr (by linarith only [h]))
  have aN {m:ℕ} (A B D:Set (alternatingGroup (Fin m)))
      (hp:∀a∈A,∀b∈B,a*b∉D):b9 A B D=0:=by
    have empty: {p:alternatingGroup (Fin m)×alternatingGroup (Fin m) |
        p.1∈A∧p.2∈B∧p.1*p.2∈D}= ∅ :=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ ⟨ha,hb,hd⟩
      exact hp a ha b hb hd
    simp [b9,empty]
  have aS:af→OMA.aY.H2:=by
    rintro ⟨C,hC,k,bS⟩
    refine ⟨8*C,by positivity,k, ?_⟩
    obtain ⟨N,hN⟩:=eventually_atTop.1 bS
    filter_upwards [eventually_ge_atTop (N+3),
      OMA.al.fD (8*C) k] with n hn ba
    cases n with
    | zero=>omega
    | succ m=>
      intro x A B D hp hB hD
      apply ba (density A) (density B) (density D) (by unfold density;positivity) hB hD
      exact aP hC (by omega :2≤ m) (hN m (by omega))
        (Classical.choice (jQ x)) A B D hp
  have aW:H1→H2→af:=by
    rintro ⟨L,hL,high⟩ ⟨C,hC,k,linear⟩
    refine ⟨C+1,by linarith,k, ?_⟩
    filter_upwards [high,linear,OMA.b4.fB L,
      OMA.b4.cX,eventually_ge_atTop 1] with m hh hl hs bW hm
    intro A B D hp
    by_contra! contrary
    have ar: (0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
    have ct:1≤Real.log m^k:=one_le_pow₀ bW
    have norm_nonneg:0≤C*Real.log m^k:=mul_nonneg hC (by linarith)
    have shift:C*Real.log m^k/m≤ (C+1)*Real.log m^k/m:=by
      apply div_le_div_of_nonneg_right _ ar.le
      rw [add_mul,one_mul];linarith
    have threshold:1/ (m:ℝ)≤ (C+1)*Real.log m^k/m:=by
      apply div_le_div_of_nonneg_right _ ar.le
      rw [add_mul,one_mul];linarith
    have a0:=threshold.trans_lt contrary
    rw [lt_min_iff,lt_min_iff] at a0
    have ha:0≤a1 A:=by unfold a1;positivity
    have hb:0≤a1 B:=by unfold a1;positivity
    have hd:0≤a1 D:=by unfold a1;positivity
    have hab:0<a1 A*a1 B:=lt_trans (by positivity) a0.1
    have cf:0<a1 B*a1 D:=lt_trans (by positivity) a0.2.1
    have cr:0<a1 D:=by
      by_contra! h
      rw [le_antisymm h hd,mul_zero] at cf;linarith
    have positive:=mul_pos hab cr
    have ab:=(hh A B D).trans (hs (a1 A) (a1 B) (a1 D)
      ha hb hd a0.1.le a0.2.1.le a0.2.2.le)
    change |b9 A B D-2*(a1 A*a1 B*a1 D)-2*aU A B D| ≤
      a1 A*a1 B*a1 D/2 at ab
    rw [aN _ _ _ hp] at ab
    have an:=hl A B D (shift.trans_lt contrary)
    change -(a1 A*a1 B*a1 D)/4≤aU A B D at an
    linarith only [(abs_le.mp ab).1,an,positive]
  intro high linear
  exact aS (aW high linear)
end OMA.b2
end
section
section
namespace OMA.aj
open Module
variable {K ι V:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V]
def weight (s:Finset ι) (i:ι):K:=if i∈s then -1 else 1
def b7 (T:ι→Module.End K V) (s:Finset ι) (v:V):Prop:=
  ∀i,T i v=weight (K:=K) s i•v
omit [Fintype ι] in
theorem jh:Function.Injective (weight (K:=K):Finset ι→ι→K):=by
  intro s t h
  ext i
  have hi:=congrFun h i
  by_cases hs:i∈s<;>by_cases ht:i∈t<;>simp_all [weight]<;>norm_num at hi
omit [Fintype ι] in
theorem iQ {I:Type*} (T:ι→Module.End K V)
    (hc:∀i j,Commute (T i) (T j)) (s:I→Finset ι) (hs:Function.Injective s)
    (v:I→V) (hv:∀i,b7 T (s i) (v i)) (hn:∀i,v i≠0):LinearIndependent K v:=by
  apply ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
    (fun i j↦Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i))).comp
    ((jh (K:=K)).comp hs)).linearIndependent _ _ hn
  intro x
  refine (Submodule.mem_iInf _).mpr fun i↦Module.End.eigenspace_le_maxGenEigenspace ?_
  exact Module.End.mem_eigenspace_iff.mpr (hv x i)
theorem jr (s t:Finset ι) (a0:s.card=t.card):
    ∃σ:Equiv.Perm ι,∀i,σ i∈t↔i∈s:=by
  classical
  let e: {i//i∈s}≃ {i//i∈t}:=Fintype.equivOfCardEq (by simpa using a0)
  refine ⟨e.extendSubtype,fun i↦ ?_⟩
  by_cases h:i∈s
  · exact iff_of_true (e.extendSubtype_mem i h) h
  · exact iff_of_false (e.extendSubtype_not_mem i h) h
theorem fZ [FiniteDimensional K V] (T:ι→Module.End K V)
    (hc:∀i j,Commute (T i) (T j))
    (lift:∀σ:Equiv.Perm ι,∃U:V≃ₗ[K] V,
      ∀i x,T (σ i) (U x)=U (T i x))
    (s:Finset ι) (x:V) (hx:b7 T s x) (a0:x≠0):
    (Fintype.card ι).choose s.card≤Module.finrank K V:=by
  classical
  let S:=(Finset.univ:Finset ι).powersetCard s.card
  have ex (j:S):∃y,b7 T j.val y∧y≠0:=by
    have card:j.val.card=s.card:=(Finset.mem_powersetCard.mp j.property).2
    obtain ⟨σ,hσ⟩:=jr s j.val card.symm
    obtain ⟨U,hU⟩:=lift σ
    refine ⟨U x, ?_,by simpa using a0⟩
    intro i
    obtain ⟨i,rfl⟩:=σ.surjective i
    rw [hU,hx i,map_smul]
    simp only [weight,hσ i]
  choose v hv hn using ex
  have hi:=iQ T hc (fun j:S↦j.val) Subtype.val_injective v hv hn
  simpa [S] using hi.fintype_card_le_finrank
theorem gO {k r:ℕ} (hr:2≤r) (aa:r+2≤k):
    k.choose 2≤k.choose r:=by
  have lo (j:ℕ) (hj:2≤j) (a0:j≤k/2):k.choose 2≤k.choose j:=by
    induction j,hj using Nat.le_induction with
    | base=>rfl
    | succ l _ ih=>exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h:r≤k/2
  · exact lo r hr h
  · rw [←Nat.choose_symm (show r≤k by omega)]
    exact lo _ (by omega) (by omega)
end OMA.aj
end
section
namespace OMA.aj
variable {K ι β V:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [DecidableEq β]
  [AddCommGroup V] [Module K V]
abbrev aD (ι β:Type*):=(ι×Bool)⊕β
def flip (i:ι):Equiv.Perm (aD ι β):=
  Equiv.swap (Sum.inl (i,false)) (Sum.inl (i,true))
def relabel (σ:Equiv.Perm ι):Equiv.Perm (aD ι β):=
  (σ.prodCongr (Equiv.refl Bool)).sumCongr (Equiv.refl β)
omit [Fintype ι] in
theorem fb (i j:ι):Commute (flip (β:=β) i) (flip j):=by
  by_cases h:i=j
  · subst j;exact Commute.refl _
  · apply Equiv.Perm.Disjoint.commute
    apply Equiv.Perm.disjoint_swap_swap
    simp [List.nodup_cons,h]
omit [Fintype ι] in
theorem k0 (σ:Equiv.Perm ι) (i:ι):
    flip (β:=β) (σ i)*relabel σ=relabel σ*flip i:=by
  symm
  simpa [flip,relabel] using Equiv.mul_swap_eq_swap_mul (relabel (β:=β) σ)
    (Sum.inl (i,false)) (Sum.inl (i,true))
theorem fN [FiniteDimensional K V]
    (ρ:Equiv.Perm (aD ι β)→*Module.End K V)
    (s:Finset ι) (x:V) (hx:b7 (fun i↦ρ (flip i)) s x) (a0:x≠0):
    (Fintype.card ι).choose s.card≤Module.finrank K V:=by
  apply fZ (fun i↦ρ (flip i)) (fun i j↦ (fb i j).map ρ) _ s x hx a0
  intro σ
  let U:V≃ₗ[K] V:=LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.toHomUnits (relabel σ))
  refine ⟨U,fun i y↦ ?_⟩
  change (ρ (flip (σ i))*ρ (relabel σ)) y=(ρ (relabel σ)*ρ (flip i)) y
  rw [←map_mul,←map_mul,k0]
theorem fE [FiniteDimensional K V]
    (ρ:Equiv.Perm (aD ι β)→*Module.End K V)
    (aa:Module.finrank K V< (Fintype.card ι).choose 2)
    (s:Finset ι) (x:V) (hx:b7 (fun i↦ρ (flip i)) s x) (a0:x≠0):
    s.card≤1∨Fintype.card ι≤ s.card+1:=by
  by_contra! h
  have af:=fN ρ s x hx a0
  have ab:=gO (by omega :2≤ s.card)
    (by omega :s.card+2≤Fintype.card ι)
  omega
end OMA.aj
end
section
namespace OMA.aj
variable {K ι V:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V]
def fp (J s t:Finset ι):Prop:=∀i∉J,i∈t↔i∈s
omit [Fintype ι] in
theorem dk (T:ι→Module.End K V) (hc:∀i j x,T i (T j x)=T j (T i x))
    (ht:∀i x,T i (T i x)=x) (p:Submodule K V) (J s:Finset ι) (v:V)
    (hv:∀i∉J,T i v=weight (K:=K) s i•v)
    (hp:∀t y,fp J s t→b7 T t y→y∈p):v∈p:=by
  classical
  induction J using Finset.induction_on generalizing s v with
  | empty=>exact hp s v (fun _ _↦Iff.rfl) (fun i↦hv i (by simp))
  | @insert j J hj ih=>
    have plus:v+T j v∈p:=by
      apply ih (s.erase j)
      · intro i hi
        by_cases hij:i=j
        · subst i;simp [weight,ht,add_comm]
        · have a0:i∉insert j J:=by simp [hij,hi]
          rw [map_add,hc i j,hv i a0,map_smul,smul_add]
          simp only [weight,Finset.mem_erase,ne_eq,hij,not_false_eq_true,true_and]
      · intro t y ha hy
        apply hp t y _ hy
        intro i hi
        have hij:i≠j:=by intro e;subst i;exact hi (Finset.mem_insert_self _ _)
        have a0:i∉J:=fun h↦hi (Finset.mem_insert_of_mem h)
        simpa [hij] using ha i a0
    have minus:v-T j v∈p:=by
      apply ih (insert j s)
      · intro i hi
        by_cases hij:i=j
        · subst i;simp [weight,ht]
        · have a0:i∉insert j J:=by simp [hij,hi]
          rw [map_sub,hc i j,hv i a0,map_smul,smul_sub]
          simp only [weight,Finset.mem_insert,hij,false_or]
      · intro t y ha hy
        apply hp t y _ hy
        intro i hi
        have hij:i≠j:=by intro e;subst i;exact hi (Finset.mem_insert_self _ _)
        have a0:i∉J:=fun h↦hi (Finset.mem_insert_of_mem h)
        simpa [hij] using ha i a0
    have h:=p.smul_mem ((2:K)⁻¹) (p.add_mem plus minus)
    have e: (v+T j v)+ (v-T j v)=(2:K)•v:=by rw [two_smul];abel
    simpa [e,smul_smul] using h
theorem kh (T:ι→Module.End K V) (hc:∀i j x,T i (T j x)=T j (T i x))
    (ht:∀i x,T i (T i x)=x) (p:Submodule K V)
    (hp:∀s v,b7 T s v→v∈p):p= ⊤ :=by
  classical
  exact top_unique fun v _↦dk T hc ht p Finset.univ ∅ v (by simp) (fun s y _ hy↦hp s y hy)
end OMA.aj
end
section
namespace OMA.aj
open Submodule
variable {K ι β V:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V]
def aX (T:ι→Module.End K V):Submodule K V:=
  span K {v | ∃s:Finset ι,s.card≤1∧b7 T s v}
omit [Fintype ι] in
theorem eL {J s t:Finset ι} (h:fp J s t):t.card≤ s.card+J.card:=by
  apply (Finset.card_le_card ?_).trans (Finset.card_union_le s J)
  intro i hi
  by_cases hj:i∈J
  · exact Finset.mem_union_right _ hj
  · exact Finset.mem_union_left _ ((h i hj).1 hi)
theorem jY (T:ι→Module.End K V) (hc:∀i j x,T i (T j x)=T j (T i x))
    (ht:∀i x,T i (T i x)=x) (hk:5≤Fintype.card ι)
    (a0:∀t y,b7 T t y→y≠0→t.card≤1∨Fintype.card ι≤t.card+1)
    (F:Module.End K V) (J:Finset ι) (hJ:J.card≤2)
    (comm:∀i∉J,∀v,T i (F v)=F (T i v)):
    (aX T).map F≤aX T:=by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro v ⟨s,hs,hv⟩
  change F v∈aX T
  apply dk T hc ht _ J s
  · intro i hi
    rw [comm i hi,hv i,map_smul]
  · intro t y ha hy
    by_cases hzero:y=0
    · simp [hzero]
    have small:=eL ha
    have hx:=a0 t y hy hzero
    exact Submodule.subset_span ⟨t,by omega,hy⟩
def aV (T:ι→Module.End K V):Submodule K V:=
  span K {v | ∃s:Finset ι,Fintype.card ι≤ s.card+1∧b7 T s v}
theorem jJ (T:ι→Module.End K V) (hc:∀i j x,T i (T j x)=T j (T i x))
    (ht:∀i x,T i (T i x)=x) (hk:5≤Fintype.card ι)
    (a0:∀t y,b7 T t y→y≠0→t.card≤1∨Fintype.card ι≤t.card+1)
    (F:Module.End K V) (J:Finset ι) (hJ:J.card≤2)
    (comm:∀i∉J,∀v,T i (F v)=F (T i v)):
    (aV T).map F≤aV T:=by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro v ⟨s,hs,hv⟩
  change F v∈aV T
  apply dk T hc ht _ J s
  · intro i hi
    rw [comm i hi,hv i,map_smul]
  · intro t y ha hy
    by_cases hzero:y=0
    · simp [hzero]
    have bound:=eL (J:=J) (s:=t) (t:=s) (fun i hi↦ (ha i hi).symm)
    have hx:=a0 t y hy hzero
    exact Submodule.subset_span ⟨t,by omega,hy⟩
theorem kq (T:ι→Module.End K V) (hc:∀i j x,T i (T j x)=T j (T i x))
    (ht:∀i x,T i (T i x)=x)
    (a0:∀t y,b7 T t y→y≠0→t.card≤1∨Fintype.card ι≤t.card+1):
    aX T⊔aV T= ⊤ :=by
  apply kh T hc ht
  intro s v hv
  by_cases h:v=0
  · simp [h]
  rcases a0 s v hv h with ab | aa
  · exact (le_sup_left:aX T≤aX T⊔aV T) (subset_span ⟨s,ab,hv⟩)
  · exact (le_sup_right:aV T≤aX T⊔aV T) (subset_span ⟨s,aa,hv⟩)
omit [CharZero K] [Fintype ι] in
theorem kj (T:ι→Module.End K V) {i j:ι} (hij:i≠j) {v:V}
    (hv:v∈aX T): ((1-T i)* (1-T j):Module.End K V) v=0:=by
  change v∈LinearMap.ker ((1-T i)* (1-T j))
  revert hv
  apply (Submodule.span_le.mpr ?_:aX T≤_)
  rintro x ⟨s,hs,hx⟩
  by_cases hj:j∈s
  · have hi:i∉s:=by
      intro hi
      have a0: ({i,j}:Finset ι)⊆s:=Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
      have c:=Finset.card_le_card a0
      simp [hij] at c
      omega
    change x-T j x-T i (x-T j x)=0
    have ei:T i x=x:=by simpa [weight,hi] using hx i
    have ej:T j x=-x:=by simpa [weight,hj] using hx j
    simp [ej,ei]
  · change x-T j x-T i (x-T j x)=0
    have ej:T j x=x:=by simpa [weight,hj] using hx j
    simp [ej]
omit [CharZero K] in
theorem k5 (T:ι→Module.End K V) {i j:ι} (hij:i≠j) {v:V}
    (hv:v∈aV T): ((1+T i)* (1+T j):Module.End K V) v=0:=by
  change v∈LinearMap.ker ((1+T i)* (1+T j))
  revert hv
  apply (Submodule.span_le.mpr ?_:aV T≤_)
  rintro x ⟨s,hs,hx⟩
  by_cases hj:j∈s
  · change x+T j x+T i (x+T j x)=0
    have ej:T j x=-x:=by simpa [weight,hj] using hx j
    simp [ej]
  · have hi:i∈s:=by
      by_contra hi
      have a0: ({i,j}:Finset ι)⊆sᶜ:=
        Finset.insert_subset (Finset.mem_compl.mpr hi) (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hj))
      have c:=Finset.card_le_card a0
      simp [hij,Finset.card_compl] at c
      have c':=Finset.card_le_univ s
      omega
    change x+T j x+T i (x+T j x)=0
    have ei:T i x=-x:=by simpa [weight,hi] using hx i
    have ej:T j x=x:=by simpa [weight,hj] using hx j
    rw [ej,map_add,ei]
    abel
end OMA.aj
end
section
namespace OMA.aj
variable {K ι β V:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [DecidableEq β]
  [Finite β] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
def block:aD ι β→Finset ι
  | Sum.inl p=> {p.1}
  | Sum.inr _=> ∅
omit [Fintype ι] [DecidableEq ι] [DecidableEq β] [Finite β] in
theorem fi (a:aD ι β): (block a).card≤1:=by
  cases a<;>simp [block]
omit [Fintype ι] [Finite β] in
theorem eK {i:ι} (a:aD ι β) (h:i∉block a):flip i a=a:=by
  apply Equiv.swap_apply_of_ne_of_ne<;>rintro rfl<;>simp [block] at h
omit [Fintype ι] [Finite β] in
theorem ic {i:ι} (a b:aD ι β)
    (h:i∉block a∪block b):Commute (flip i) (Equiv.swap a b):=by
  have ha:i∉block a:=fun hi↦h (Finset.mem_union_left _ hi)
  have hb:i∉block b:=fun hi↦h (Finset.mem_union_right _ hi)
  exact (Equiv.mul_swap_eq_swap_mul (flip i) a b).trans (by rw [eK a ha,eK b hb])
theorem jA (ρ:Equiv.Perm (aD ι β)→*Module.End K V)
    (hk:5≤Fintype.card ι) (ab:Module.finrank K V< (Fintype.card ι).choose 2):
    let T:=fun i:ι↦ρ (flip i)
    aX T⊔aV T= ⊤ ∧
    (∀σ v,v∈aX T→ρ σ v∈aX T)∧
    (∀σ v,v∈aV T→ρ σ v∈aV T):=by
  let T:=fun i:ι↦ρ (flip i)
  have hc (i j:ι) (x:V):T i (T j x)=T j (T i x):=
    congrArg (fun F:Module.End K V↦F x) ((fb i j).map ρ).eq
  have ht (i:ι) (x:V):T i (T i x)=x:=by
    change (ρ (flip i)*ρ (flip i)) x=x
    rw [←map_mul,flip,Equiv.swap_mul_self,map_one]
    rfl
  have he:=fE ρ ab
  refine ⟨kq T hc ht he, ?_⟩
  have aa (a b:aD ι β):
      (aX T).map (ρ (Equiv.swap a b))≤aX T∧
      (aV T).map (ρ (Equiv.swap a b))≤aV T:=by
    let J:=block a∪block b
    have hJ:J.card≤2:=(Finset.card_union_le _ _).trans (Nat.add_le_add (fi a) (fi b))
    have comm (i:ι) (hi:i∉J) (v:V):T i (ρ (Equiv.swap a b) v)=ρ (Equiv.swap a b) (T i v):=
      congrArg (fun F:Module.End K V↦F v) ((ic a b hi).map ρ).eq
    exact ⟨jY T hc ht hk he _ J hJ comm,jJ T hc ht hk he _ J hJ comm⟩
  have a0 (p:Submodule K V) (h:∀a b,p.map (ρ (Equiv.swap a b))≤p)
      (σ:Equiv.Perm (aD ι β)):∀v∈p,ρ σ v∈p:=by
    induction σ using Equiv.Perm.swap_induction_on with
    | one=>simp
    | swap_mul σ a b _ ih=>
      intro v hv
      rw [map_mul]
      exact h a b ⟨ρ σ v,ih v hv,rfl⟩
  exact ⟨a0 _ (fun a b↦ (aa a b).1),a0 _ (fun a b↦ (aa a b).2)⟩
end OMA.aj
end
section
open Equiv
namespace OMA.aq
variable {X:Type*} [DecidableEq X]
def bA (f:Perm X→ℝ):Prop:=∀ (σ:Perm X) (a b c d:X),
  a≠b→c≠d→a≠c→a≠d→b≠c→b≠d→
  f σ-f (σ*swap a b)-f (σ*swap c d)+f ((σ*swap a b)*swap c d)=0
def aT (f:Perm X→ℝ) (i j:X) (σ:Perm X):ℝ:=f σ-f (σ*swap i j)
theorem ie {f:Perm X→ℝ} (H:bA f) {i j:X} (hij:i≠j)
    (σ:Perm X) (a b:X) (a0:a≠i) (aa:a≠j) (ab:b≠i) (af:b≠j):
    aT f i j (σ*swap a b)=aT f i j σ:=by
  by_cases hab:a=b
  · subst b;rw [swap_self];change aT f i j (σ*1)=_;rw [mul_one]
  have h:=H σ a b i j hab hij a0 aa ab af
  unfold aT
  linarith only [h]
theorem eQ {f:Perm X→ℝ} (H:bA f)
    (σ:Perm X) (a b c d:X) (hab:a≠b) (an:c≠d) (a0:a≠c) (aa:a≠d)
    (ab:b≠c) (af:b≠d):
    f σ-f (swap a b*σ)-f (swap c d*σ)+f (swap a b* (swap c d*σ))=0:=by
  have h:=H σ (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d)
    (σ.symm.injective.ne hab) (σ.symm.injective.ne an) (σ.symm.injective.ne a0)
    (σ.symm.injective.ne aa) (σ.symm.injective.ne ab) (σ.symm.injective.ne af)
  have left (u v:X):σ*swap (σ.symm u) (σ.symm v)=swap u v*σ:=by
    simp only [Equiv.mul_swap_eq_swap_mul,apply_symm_apply]
  rw [left a b,left c d,mul_assoc,left c d] at h
  exact h
theorem gf {f:Perm X→ℝ} (H:bA f) (i j:X)
    (σ:Perm X) (a b c d:X) (hab:a≠b) (an:c≠d) (a0:a≠c) (aa:a≠d)
    (ab:b≠c) (af:b≠d):
    aT f i j σ-aT f i j (swap a b*σ)-
      aT f i j (swap c d*σ)+aT f i j (swap a b* (swap c d*σ))=0:=by
  have h:=eQ H σ a b c d hab an a0 aa ab af
  have h':=eQ H (σ*swap i j) a b c d hab an a0 aa ab af
  simp only [aT,mul_assoc]
  linarith only [h,h']
theorem jk {f:Perm X→ℝ} (i j:X) (σ:Perm X):
    aT f i j (σ*swap i j)=-aT f i j σ:=by
  simp [aT,mul_assoc,neg_sub]
theorem gv {f:Perm X→ℝ} (H:bA f) (i j:X)
    (F:X→X→ℝ) (factor:∀σ,aT f i j σ=F (σ i) (σ j))
    (relabel:∀a c:X,a≠c→∃σ:Perm X,σ i=a∧σ j=c)
    (a b c d:X) (hab:a≠b) (aN:c≠d) (a0:a≠c) (aa:a≠d) (ab:b≠c) (af:b≠d):
    F a c-F b c-F a d+F b d=0:=by
  obtain ⟨σ,an,ar⟩:=relabel a c a0
  have h:=gf H i j σ a b c d hab aN a0 aa ab af
  simp only [factor,Equiv.Perm.mul_apply,an,ar,swap_apply_left,
    swap_apply_of_ne_of_ne a0 aa,swap_apply_of_ne_of_ne a0.symm ab.symm,
    swap_apply_of_ne_of_ne aa.symm af.symm] at h
  exact h
theorem iD {f:Perm X→ℝ} (i j:X) (F:X→X→ℝ)
    (factor:∀σ,aT f i j σ=F (σ i) (σ j)) (diagonal:∀x,F x x=0)
    (relabel:∀a b:X,a≠b→∃σ:Perm X,σ i=a∧σ j=b) (a b:X):
    F a b=-F b a:=by
  by_cases hab:a=b
  · subst b;simp [diagonal]
  obtain ⟨σ,a0,aa⟩:=relabel b a (Ne.symm hab)
  have h:=jk (f:=f) i j σ
  simpa only [factor,Equiv.Perm.mul_apply,swap_apply_left,swap_apply_right,a0,aa] using h
end OMA.aq
end
section
namespace OMA.aq
open Equiv
variable {X:Type*} [Fintype X] [DecidableEq X]
omit [Fintype X] in
theorem cO (a b i j:X) (hab:a≠b) (hij:i≠j):
    ∃σ:Perm X,σ a=i∧σ b=j:=by
  let s:=Equiv.swap a i
  have ha:s a=i:=Equiv.swap_apply_left _ _
  have a0:s b≠i:=fun h=>hab (s.injective (ha.trans h.symm))
  refine ⟨Equiv.swap (s b) j*s, ?_, ?_⟩
  · rw [Perm.mul_apply,ha,Equiv.swap_apply_of_ne_of_ne a0.symm hij]
  · exact Equiv.swap_apply_left _ _
theorem ij (w:Perm X→ℝ) (a b:X)
    (inv:∀ (σ:Perm X) (i j:X),i≠a→i≠b→j≠a→j≠b→
      w (σ*Equiv.swap i j)=w σ)
    (σ g:Perm X) (ha:g a=a) (hb:g b=b):w (σ*g)=w σ:=by
  classical
  let p:X→Prop:=fun x=>x≠a∧x≠b
  have hg:g∈ (Perm.ofSubtype:Perm (Subtype p)→*Perm X).range:=by
    rw [Perm.mem_range_ofSubtype_iff]
    intro x hx
    have hn:g x≠x:=Perm.mem_support.mp hx
    exact ⟨fun h=>hn (h▸ha),fun h=>hn (h▸hb)⟩
  obtain ⟨k,rfl⟩:=hg
  clear ha hb
  induction k using Perm.swap_induction_on' with
  | one=>simp
  | mul_swap k i j _ ih=>
    rw [map_mul,Perm.ofSubtype_swap_eq,←mul_assoc,
      inv _ _ _ i.property.1 i.property.2 j.property.1 j.property.2,ih]
theorem jL (w:Perm X→ℝ) (a b:X)
    (inv:∀ (σ:Perm X) (i j:X),i≠a→i≠b→j≠a→j≠b→
      w (σ*Equiv.swap i j)=w σ)
    (σ τ:Perm X) (ha:σ a=τ a) (hb:σ b=τ b):w σ=w τ:=by
  have fix {i:X} (h:σ i=τ i): (σ⁻¹*τ) i=i:=by
    simp [Perm.mul_apply,←h]
  simpa only [mul_inv_cancel_left] using
    (ij w a b inv σ (σ⁻¹*τ) (fix ha) (fix hb)).symm
theorem k7 (w:Perm X→ℝ) (a b:X) (hab:a≠b)
    (inv:∀ (σ:Perm X) (i j:X),i≠a→i≠b→j≠a→j≠b→
      w (σ*Equiv.swap i j)=w σ):
    ∃F:X→X→ℝ,(∀i,F i i=0)∧∀σ:Perm X,w σ=F (σ a) (σ b):=by
  classical
  let F (i j:X):ℝ:=if h:i≠j then w (Classical.choose (cO a b i j hab h)) else 0
  refine ⟨F,fun i=>by simp [F], ?_⟩
  intro σ
  have h:σ a≠σ b:=σ.injective.ne hab
  rw [show F (σ a) (σ b)=w (Classical.choose (cO a b (σ a) (σ b) hab h)) by simp [F,h]]
  obtain ⟨h₁,h₂⟩:=Classical.choose_spec (cO a b (σ a) (σ b) hab h)
  exact jL w a b inv _ _ h₁.symm h₂.symm
end OMA.aq
end
section
open Finset Equiv
namespace OMA.aq
variable {X:Type*} [Fintype X] [DecidableEq X]
def bL (f:Perm X→ℝ):Prop:=
  ∀i j:X,(∑σ:Perm X,if σ i=j then f σ else 0)=0
theorem ep {f:Perm X→ℝ} (hm:bL f) (i:X) (h:X→ℝ):
    (∑σ:Perm X,f σ*h (σ i))=0:=by
  classical
  calc
    _=∑j:X,(∑σ:Perm X,if σ i=j then f σ else 0)*h j:=by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      simp [ite_mul]
    _=∑j:X,0*h j:=Finset.sum_congr rfl (fun j _=>congrArg (fun t:ℝ=>t*h j) (hm i j))
    _=0:=by simp
theorem gh {f:Perm X→ℝ} (hm:bL f) (i j:X)
    (h:X→ℝ) (hg:∀σ:Perm X,f σ-f (σ*swap i j)=h (σ i)-h (σ j))
    (σ:Perm X):f (σ*swap i j)=f σ:=by
  classical
  let s:=swap i j
  have ortho: (∑τ:Perm X,f τ* (f τ-f (τ*s)))=0:=by
    change (∑τ:Perm X,f τ* (f τ-f (τ*swap i j)))=0
    simp_rw [hg,mul_sub,Finset.sum_sub_distrib,ep hm,sub_zero]
  have norm: (∑τ:Perm X,f (τ*s)^2)=∑τ:Perm X,f τ^2:=
    Equiv.sum_comp (Equiv.mulRight s) (fun τ=>f τ^2)
  have a0: (∑τ:Perm X,(f (τ*s)-f τ)^2)=0:=by
    calc
      _=∑τ:Perm X,((f (τ*s))^2- (f τ)^2+2* (f τ* (f τ-f (τ*s)))):=
        Finset.sum_congr rfl (fun _ _=>by ring)
      _=0:=by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,norm,ortho];ring
  have eq:=(Finset.sum_eq_zero_iff_of_nonneg (fun τ _=>sq_nonneg (f (τ*s)-f τ))).mp a0 σ (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
theorem hQ [Nonempty X] (f:Perm X→ℝ) (hm:bL f)
    (ab:∀i j:X,i≠j→∃h:X→ℝ,∀σ:Perm X,
      f σ-f (σ*swap i j)=h (σ i)-h (σ j)):∀σ:Perm X,f σ=0:=by
  classical
  have a0 (σ:Perm X):f σ=f 1:=by
    induction σ using Equiv.Perm.swap_induction_on' with
    | one=>rfl
    | mul_swap τ i j hne ih=>
      obtain ⟨h,hg⟩:=ab _ _ hne
      exact (gh hm i j h hg τ).trans ih
  have z:=ep hm (Classical.arbitrary X) (fun _=>1)
  simp_rw [mul_one,a0,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
  have aa: (0:ℝ)<Fintype.card (Perm X):=by exact_mod_cast Fintype.card_pos
  exact fun σ=> (a0 σ).trans ((mul_eq_zero.mp z).resolve_left aa.ne')
end OMA.aq
end
section
open Finset
namespace OMA.aq
variable {X:Type*} [Fintype X] [DecidableEq X]
def cK (F:X→X→ℝ):Prop:=∀i j k l,i≠j→k≠l→
  i≠k→i≠l→j≠k→j≠l→F i k-F j k-F i l+F j l=0
theorem jG (hm:4≤Fintype.card X) (F:X→X→ℝ)
    (a0:∀i j,F i j=-F j i) (aa:cK F) (i j k:X):
    F i j+F j k+F k i=0:=by
  have diag (i:X):F i i=0:=by linarith only [a0 i i]
  by_cases hij:i=j
  · subst j;linarith only [diag i,a0 k i]
  by_cases ab:i=k
  · subst k;linarith only [diag i,a0 i j]
  by_cases af:j=k
  · subst k;linarith only [diag j,a0 i j]
  have sz: ({i,j,k}:Finset X).card< (Finset.univ:Finset X).card:=by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨l,_,hl⟩:=Finset.exists_mem_notMem_of_card_lt_card sz
  have an:l≠i:=fun h=>hl (by simp [h])
  have ar:l≠j:=fun h=>hl (by simp [h])
  have aN:l≠k:=fun h=>hl (by simp [h])
  have r1:=aa i l j k an.symm af hij ab ar aN
  have r2:=aa j i k l (Ne.symm hij) aN.symm af ar.symm ab an.symm
  have r3:=aa l j i k ar ab an aN (Ne.symm hij) af
  linarith only [r1,r2,r3,a0 j i,a0 k i,a0 j l,a0 l i]
theorem eZ (hm:4≤Fintype.card X) (F:X→X→ℝ)
    (a0:∀i j,F i j=-F j i) (aa:cK F) (base i j:X):
    F i j=F i base-F j base:=by
  linarith only [jG hm F a0 aa i j base,a0 base i]
theorem kE (hm:4≤Fintype.card X) (F:X→X→ℝ)
    (aa:∀i j,F i j=-F j i) (a0:cK F)
    (aK:∀i,∑j,F i j=0) (i j:X):F i j=0:=by
  have point (z:X):F i z-F j z=F i j:=(eZ hm F aa a0 z i j).symm
  have sum:=Finset.sum_congr (s₁:=(univ:Finset X)) rfl (fun z _=>point z)
  rw [Finset.sum_sub_distrib,aK,aK] at sum
  simp only [sub_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  exact (mul_eq_zero.mp sum.symm).resolve_left (by exact_mod_cast (show Fintype.card X≠0 by omega))
end OMA.aq
end
section
open Equiv
namespace OMA.aq
variable {X:Type*} [Fintype X] [DecidableEq X]
theorem gG (hm:4≤Fintype.card X) {f:Perm X→ℝ} (H:bA f)
    (i j:X) (hij:i≠j):
    ∃h:X→ℝ,∀σ:Perm X,f σ-f (σ*swap i j)=h (σ i)-h (σ j):=by
  classical
  obtain ⟨F,aa,a0⟩:=k7 (aT f i j) i j hij (ie H hij)
  have relabel:=cO i j
  have rel:∀a b:X,a≠b→∃σ:Perm X,σ i=a∧σ j=b:=
    fun a b hab=>relabel a b hij hab
  have af:=iD i j F a0 aa rel
  have ab:cK F:=gv H i j F a0 rel
  exact ⟨fun x=>F x i,fun σ=> (a0 σ).trans (eZ hm F af ab i (σ i) (σ j))⟩
theorem eG (hm:4≤Fintype.card X) (f:Perm X→ℝ)
    (hzero:bL f) (H:bA f):∀σ,f σ=0:=by
  haveI:Nonempty X:=Fintype.card_pos_iff.mp (by omega)
  exact hQ f hzero (gG hm H)
end OMA.aq
end
section
open Equiv Finset
namespace OMA.aq
variable {X:Type*} [Fintype X] [DecidableEq X]
def cS (f:Perm X→ℝ) (σ:Perm X):ℝ:=(Perm.sign σ:ℝ)*f σ
def dg (f:Perm X→ℝ):Prop:=∀ (σ:Perm X) (a b c d:X),
  a≠b→c≠d→a≠c→a≠d→b≠c→b≠d→
  f σ+f (σ*swap a b)+f (σ*swap c d)+f ((σ*swap a b)*swap c d)=0
theorem iZ {f:Perm X→ℝ} (hf:dg f):
    bA (cS f):=by
  intro σ a b c d hab a0 aa ab af an
  have h:=hf σ a b c d hab a0 aa ab af an
  unfold cS
  simp [Perm.sign_mul,Perm.sign_swap hab,Perm.sign_swap a0]
  linear_combination (Perm.sign σ:ℝ)*h
theorem gy (hm:4≤Fintype.card X) (f:Perm X→ℝ)
    (hzero:bL (cS f)) (H:dg f):∀σ,f σ=0:=by
  intro σ
  have hx:=eG hm _ hzero (iZ H) σ
  have hs: (Perm.sign σ:ℝ)≠0:=by exact_mod_cast (Perm.sign σ).ne_zero
  exact (mul_eq_zero.mp hx).resolve_left hs
end OMA.aq
end
section
open Finset Equiv
namespace OMA.aO
variable {X:Type*} [Fintype X] [DecidableEq X]
abbrev Permutation (X:Type*):=Equiv.Perm X
def aH (g:Permutation X):ℝ:=((Equiv.Perm.sign g:ℤˣ):ℤ)
theorem fl (g t:Permutation X):aH (g*t)=aH g*aH t:=by
  simp [aH]
theorem jM {g:Permutation X} (h:Equiv.Perm.sign g=1):aH g=1:=by
  simp [aH,h]
theorem ds {g:Permutation X} (h:Equiv.Perm.sign g=-1):aH g=-1:=by
  simp [aH,h]
theorem kp (g:Permutation X):aH g*aH g=1:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · simp [jM h]
  · simp [ds h]
def twist (f:Permutation X→ℝ):Permutation X→ℝ:=fun g=>aH g*f g
theorem eS:Function.Involutive (twist (X:=X)):=by
  intro f
  funext g
  simp only [twist,←mul_assoc,kp,one_mul]
def fm: (Permutation X→ℝ)≃ₗ[ℝ] (Permutation X→ℝ) where
  toFun:=twist
  invFun:=twist
  left_inv:=eS
  right_inv:=eS
  map_add' f b:=funext fun g=>mul_add _ _ _
  map_smul' c f:=by
    funext g
    change aH g*(c*f g)=c*(aH g*f g)
    ring
theorem k9 (t:Permutation X) (f:Permutation X→ℝ):
    (fun g=>twist f (g*t))=aH t•twist (fun g=>f (g*t)):=by
  funext g
  change aH (g*t)*f (g*t)=aH t* (aH g*f (g*t))
  rw [fl]
  ring
theorem kT (W:Submodule ℝ (Permutation X→ℝ))
    (hs:∀ (t:Permutation X) (f:Permutation X→ℝ),f∈W→ (fun g=>f (g*t))∈W)
    (t:Permutation X) (F:Permutation X→ℝ) (hF:F∈W.map fm.toLinearMap):
    (fun g=>F (g*t))∈W.map fm.toLinearMap:=by
  rcases hF with ⟨f,hf,rfl⟩
  change (fun g=>twist f (g*t))∈_
  rw [k9]
  exact Submodule.smul_mem _ _ ⟨_,hs t f hf,rfl⟩
theorem dO (f:Permutation X→ℝ)
    (h:∀ (ε:ℤˣ) (i j:X),(∑g:Permutation X,
      if Equiv.Perm.sign g=ε∧g i=j then f g else 0)=0) (i j:X):
    (∑g:Permutation X,if g i=j then f g else 0)=0∧
    (∑g:Permutation X,if g i=j then twist f g else 0)=0:=by
  classical
  let e (g:Permutation X):ℝ:=if Equiv.Perm.sign g=1∧g i=j then f g else 0
  let o (g:Permutation X):ℝ:=if Equiv.Perm.sign g=-1∧g i=j then f g else 0
  have he:∑g,e g=0:=h 1 i j
  have ho:∑g,o g=0:=h (-1) i j
  have pt (g:Permutation X):
      (if g i=j then f g else 0)=e g+o g∧
      (if g i=j then twist f g else 0)=e g-o g:=by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with s | s<;>by_cases q:g i=j<;>
      simp [e,o,twist,aH,s,q]
  constructor
  · simp_rw [fun g=> (pt g).1,Finset.sum_add_distrib,he,ho,add_zero]
  · simp_rw [fun g=> (pt g).2,Finset.sum_sub_distrib,he,ho,sub_zero]
theorem kC (f:Permutation X→ℝ) (g t r:Permutation X)
    (ht:Equiv.Perm.sign t=-1) (hr:Equiv.Perm.sign r=-1):
    twist f g-twist f (g*t)-twist f (g*r)+twist f (g*t*r)=
      aH g* (f g+f (g*t)+f (g*r)+f (g*t*r)):=by
  simp only [twist,fl,ds ht,ds hr]
  ring
end OMA.aO
end
section
open Equiv Finset
namespace OMA.aq
variable {X:Type*}
def fu (W:Submodule ℝ (Perm X→ℝ))
    (a0:∀ (t:Perm X) (x:Perm X→ℝ),x∈W→ (fun g=>x (g*t))∈W):
    Perm X→*Module.End ℝ W where
  toFun t:={
    toFun:=fun x=> ⟨fun g=>x.val (g*t),a0 t x.val x.property⟩
    map_add':=by intro x y;rfl
    map_smul':=by intro c x;rfl}
  map_one':=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext g
    simp only [mul_one]
    rfl
  map_mul' t s:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext g
    change x.val (g*(t*s))=x.val ((g*t)*s)
    rw [mul_assoc]
theorem kQ (W:Submodule ℝ (Perm X→ℝ))
    (a0:∀ (t:Perm X) (x:Perm X→ℝ),x∈W→ (fun g=>x (g*t))∈W)
    (t:Perm X) (x:W) (g:Perm X): (fu W a0 t x).val g=x.val (g*t):=rfl
theorem ez [Fintype X] [DecidableEq X] (f:Perm X→ℝ)
    (h:∀ (ε:ℤˣ) (i j:X),(∑g:Perm X,
      if Equiv.Perm.sign g=ε∧g i=j then f g else 0)=0):
    bL f∧bL (cS f):=by
  exact ⟨fun i j=> (OMA.aO.dO f h i j).1,
    fun i j=> (OMA.aO.dO f h i j).2⟩
end OMA.aq
end
section
open Equiv
namespace OMA.aq
variable {X:Type*} [Fintype X] [DecidableEq X]
def bn (a b c d:X):Prop:=a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧c≠d
private def fy (a b c d:X) (h:bn a b c d):Fin 4↪X where
  toFun:= ![a,b,c,d]
  inj':=by
    obtain ⟨hab,a0,aa,ab,af,an⟩:=h
    intro i j e
    fin_cases i<;>fin_cases j<;>simp_all
theorem jX (a b c d p q r s:X) (h:bn a b c d) (h':bn p q r s):
    ∃τ:Perm X,τ a=p∧τ b=q∧τ c=r∧τ d=s:=by
  letI:MulAction.IsMultiplyPretransitive (Perm X) X 4:=Perm.isMultiplyPretransitive X 4
  obtain ⟨τ,ht⟩:=MulAction.exists_smul_eq (M:=Perm X) (fy a b c d h) (fy p q r s h')
  exact ⟨τ,DFunLike.congr_fun ht (0:Fin 4),DFunLike.congr_fun ht (1:Fin 4),
    DFunLike.congr_fun ht (2:Fin 4),DFunLike.congr_fun ht (3:Fin 4)⟩
def bu (sign:ℝ) (f:Perm X→ℝ) (σ:Perm X) (a b c d:X):ℝ:=
  f σ+sign*f (σ*swap a b)+sign*f (σ*swap c d)+f ((σ*swap a b)*swap c d)
theorem eV (sign:ℝ) (f:Perm X→ℝ) (p q r s:X) (h':bn p q r s)
    (fixed:∀τ σ:Perm X,bu sign (fun γ=>f (γ*τ)) σ p q r s=0)
    (σ:Perm X) (a b c d:X) (h:bn a b c d):bu sign f σ a b c d=0:=by
  obtain ⟨τ,rfl,rfl,rfl,rfl⟩:=jX a b c d p q r s h h'
  have H:=fixed τ (σ*τ⁻¹)
  have conj (i j:X):swap (τ i) (τ j)=τ*swap i j*τ⁻¹:=Equiv.swap_apply_apply τ i j
  simpa [bu,conj,mul_assoc] using H
theorem iS (f:Perm X→ℝ) (p q r s:X) (h':bn p q r s)
    (fixed:∀τ σ:Perm X,bu (-1) (fun γ=>f (γ*τ)) σ p q r s=0):
    bA f:=by
  intro σ a b c d hab an a0 aa ab af
  simpa [bu,sub_eq_add_neg] using
    eV (-1) f p q r s h' fixed σ a b c d ⟨hab,a0,aa,ab,af,an⟩
theorem j9 (f:Perm X→ℝ) (p q r s:X) (h':bn p q r s)
    (fixed:∀τ σ:Perm X,bu 1 (fun γ=>f (γ*τ)) σ p q r s=0):
    dg f:=by
  intro σ a b c d hab an a0 aa ab af
  simpa [bu] using eV 1 f p q r s h' fixed σ a b c d ⟨hab,a0,aa,ab,af,an⟩
end OMA.aq
end
section
open Equiv OMA.aj
namespace OMA.aq
variable {ι β:Type*} [DecidableEq ι] [DecidableEq β]
omit [DecidableEq ι] [DecidableEq β] in
theorem gV {i j:ι} (hij:i≠j):
    bn (X:=aD ι β) (.inl (i,false)) (.inl (i,true)) (.inl (j,false)) (.inl (j,true)):=by
  simp [bn,hij]
section Operators
variable (V:Submodule ℝ (Perm (aD ι β)→ℝ))
variable (ρ:Perm (aD ι β)→*Module.End ℝ V)
variable (heval:∀ (g:Perm (aD ι β)) (v:V) (σ:Perm (aD ι β)),
    ((ρ g v:V):Perm (aD ι β)→ℝ) σ=(v:Perm (aD ι β)→ℝ) (σ*g))
include heval
theorem jm (i j:ι) (v:V)
    (h: ((1-ρ (OMA.aj.flip (β:=β) i))* (1-ρ (OMA.aj.flip (β:=β) j)):Module.End ℝ V) v=0)
    (σ:Perm (aD ι β)):
    bu (-1) v.val σ (.inl (i,false)) (.inl (i,true)) (.inl (j,false)) (.inl (j,true))=0:=by
  change v-ρ (OMA.aj.flip (β:=β) j) v-ρ (OMA.aj.flip (β:=β) i) (v-ρ (OMA.aj.flip (β:=β) j) v)=0 at h
  rw [map_sub] at h
  have pv:=congrArg (fun u:V=>u.val σ) h
  change v.val σ- (ρ (OMA.aj.flip (β:=β) j) v).val σ- ((ρ (OMA.aj.flip (β:=β) i) v).val σ- (ρ (OMA.aj.flip (β:=β) i) (ρ (OMA.aj.flip (β:=β) j) v)).val σ)=0 at pv
  simp only [heval] at pv
  change v.val σ+ (-1)*v.val (σ*OMA.aj.flip (β:=β) i)+ (-1)*v.val (σ*OMA.aj.flip (β:=β) j)+v.val ((σ*OMA.aj.flip (β:=β) i)*OMA.aj.flip (β:=β) j)=0
  linarith only [pv]
theorem jz (i j:ι) (v:V)
    (h: ((1+ρ (OMA.aj.flip (β:=β) i))* (1+ρ (OMA.aj.flip (β:=β) j)):Module.End ℝ V) v=0)
    (σ:Perm (aD ι β)):
    bu 1 v.val σ (.inl (i,false)) (.inl (i,true)) (.inl (j,false)) (.inl (j,true))=0:=by
  change v+ρ (OMA.aj.flip (β:=β) j) v+ρ (OMA.aj.flip (β:=β) i) (v+ρ (OMA.aj.flip (β:=β) j) v)=0 at h
  rw [map_add] at h
  have pv:=congrArg (fun u:V=>u.val σ) h
  change v.val σ+ (ρ (OMA.aj.flip (β:=β) j) v).val σ+ ((ρ (OMA.aj.flip (β:=β) i) v).val σ+ (ρ (OMA.aj.flip (β:=β) i) (ρ (OMA.aj.flip (β:=β) j) v)).val σ)=0 at pv
  simp only [heval] at pv
  change v.val σ+1*v.val (σ*OMA.aj.flip (β:=β) i)+1*v.val (σ*OMA.aj.flip (β:=β) j)+v.val ((σ*OMA.aj.flip (β:=β) i)*OMA.aj.flip (β:=β) j)=0
  linarith only [pv]
end Operators
end OMA.aq
end
section
open Equiv Finset
namespace OMA.aO
variable {X Y:Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
def relabel (e:X≃Y): (Equiv.Perm X→ℝ)≃ₗ[ℝ] (Equiv.Perm Y→ℝ) where
  toFun f:=fun g=>f (e.permCongr.symm g)
  invFun f:=fun g=>f (e.permCongr g)
  left_inv f:=by funext g;exact congrArg f (e.permCongr.symm_apply_apply g)
  right_inv f:=by funext g;exact congrArg f (e.permCongr.apply_symm_apply g)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem ja (e:X≃Y) (g t:Equiv.Perm X):
    e.permCongr (g*t)=e.permCongr g*e.permCongr t:=by
  ext i
  simp [Equiv.Perm.mul_apply]
theorem jO (e:X≃Y) (f:Equiv.Perm X→ℝ) (t:Equiv.Perm Y):
    (fun g=>relabel e f (g*t))=
      relabel e (fun g=>f (g*e.permCongr.symm t)):=by
  funext g
  change f (e.symm.permCongr (g*t))=f (e.symm.permCongr g*e.symm.permCongr t)
  rw [ja]
theorem jc (e:X≃Y) (f:Equiv.Perm X→ℝ)
    (ε:ℤˣ) (i j:Y):
    (∑g:Equiv.Perm Y,if Equiv.Perm.sign g=ε∧g i=j then relabel e f g else 0)=
    ∑h:Equiv.Perm X,if Equiv.Perm.sign h=ε∧h (e.symm i)=e.symm j then f h else 0:=by
  classical
  calc
    _=∑h:Equiv.Perm X,if Equiv.Perm.sign (e.permCongr h)=ε∧e.permCongr h i=j
        then relabel e f (e.permCongr h) else 0:=
      (Equiv.sum_comp e.permCongr (fun g=>if Equiv.Perm.sign g=ε∧g i=j then relabel e f g else 0)).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro h _
      have cond:e.permCongr h i=j↔h (e.symm i)=e.symm j:=by
        change e (h (e.symm i))=j↔_
        exact e.apply_eq_iff_eq_symm_apply
      have val:relabel e f (e.permCongr h)=f h:=congrArg f (e.permCongr.symm_apply_apply h)
      simp only [Equiv.Perm.sign_permCongr,cond,val]
def cw (X:Type*) [Fintype X] [DecidableEq X] (d:ℕ):Prop:=
  ∀V:Submodule ℝ (Equiv.Perm X→ℝ),V≠ ⊥ →
    (∀ (t:Equiv.Perm X) (f:Equiv.Perm X→ℝ),f∈V→ (fun g=>f (g*t))∈V)→
    (∀f∈V,∀ (ε:ℤˣ) (i j:X),(∑g:Equiv.Perm X,
      if Equiv.Perm.sign g=ε∧g i=j then f g else 0)=0)→d≤Module.finrank ℝ V
theorem gN (e:X≃Y) (d:ℕ)
    (a0:cw Y d):cw X d:=by
  intro V hV aa ab
  let F:=relabel e
  let U:=V.map F.toLinearMap
  have dim:Module.finrank ℝ U=Module.finrank ℝ V:=LinearEquiv.finrank_map_eq F V
  have hU:U≠ ⊥ :=by
    intro hb
    apply hV (eq_bot_iff.mpr ?_)
    intro f hf
    have hu:F f∈U:=⟨_,hf,rfl⟩
    rw [hb,Submodule.mem_bot] at hu
    rw [Submodule.mem_bot]
    exact F.injective (hu.trans F.map_zero.symm)
  rw [←dim]
  apply a0 U hU
  · intro t b hb
    rcases hb with ⟨f,hf,rfl⟩
    change (fun g=>relabel e f (g*t))∈U
    rw [jO]
    exact ⟨_,aa _ f hf,rfl⟩
  · intro b hb ε i j
    rcases hb with ⟨f,hf,rfl⟩
    exact (jc e f ε i j).trans (ab f hf ε _ _)
end OMA.aO
end
section
open Equiv OMA.aj
namespace OMA.aq
theorem gx (ι β:Type*) [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] (hk:5≤Fintype.card ι):
    OMA.aO.cw (aD ι β) ((Fintype.card ι).choose 2):=by
  classical
  intro W hW aP aa
  by_contra! small
  let X:=aD ι β
  let ρ:Perm X→*Module.End ℝ W:=fu W aP
  let T:ι→Module.End ℝ W:=fun i=>ρ (flip i)
  have a0 (t:Perm X) (v:W) (g:Perm X): (ρ t v).val g=v.val (g*t):=rfl
  have hx:4≤Fintype.card X:=by
    simp only [X,aD,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    omega
  haveI:Nontrivial ι:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hij⟩:=exists_pair_ne ι
  have four:=gV (β:=β) hij
  obtain ⟨ar,af,ab⟩:=jA ρ hk small
  have aN:aX T≤ ⊥ :=by
    intro v hv
    apply (Submodule.mem_bot ℝ).mpr
    apply Subtype.ext
    funext σ
    apply eG hx v.val (ez v.val (aa v.val v.property)).1 _ σ
    apply iS v.val _ _ _ _ four
    intro τ g
    exact jm W ρ a0 i j (ρ τ v) (kj T hij (af τ v hv)) g
  have an:aV T≤ ⊥ :=by
    intro v hv
    apply (Submodule.mem_bot ℝ).mpr
    apply Subtype.ext
    funext σ
    apply gy hx v.val (ez v.val (aa v.val v.property)).2 _ σ
    apply j9 v.val _ _ _ _ four
    intro τ g
    exact jz W ρ a0 i j (ρ τ v) (k5 T hij (ab τ v hv)) g
  have trivial : (⊤ :Submodule ℝ W)≤ ⊥ :=ar▸sup_le aN an
  apply hW (eq_bot_iff.mpr ?_)
  intro f hf
  have h: (⟨f,hf⟩:W)=0:=(Submodule.mem_bot ℝ).mp
    (trivial (Submodule.mem_top: (⟨f,hf⟩:W)∈ (⊤ :Submodule ℝ W)))
  exact (Submodule.mem_bot ℝ).mpr (congrArg Subtype.val h)
end OMA.aq
end
section
open Finset Equiv
namespace OMA.aO
variable {G:Type*} [Group G] (H:Subgroup G)
def bF (t:G) (f:G→ℝ):H→ℝ:=fun h=>f (h.val*t)
def induced (W:Submodule ℝ (H→ℝ)):Submodule ℝ (G→ℝ) where
  carrier:={f | ∀t,bF H t f∈W}
  zero_mem':=fun _=>W.zero_mem
  add_mem':=fun hf hg t=>W.add_mem (hf t) (hg t)
  smul_mem':=fun c _ hf t=>W.smul_mem c (hf t)
theorem right_mem (W:Submodule ℝ (H→ℝ)) {f:G→ℝ} (hf:f∈induced H W) (t:G):
    (fun g=>f (g*t))∈induced H W:=by
  intro p
  change (fun h:H=>f ((h.val*p)*t))∈W
  simp_rw [mul_assoc]
  exact hf (p*t)
noncomputable def extend (f:H→ℝ) (x:G):ℝ:=by
  classical
  exact if hx:x∈H then f ⟨x,hx⟩ else 0
@[simp] theorem extend_coe (f:H→ℝ) (x:H):extend H f x.val=f x:=by
  simp [extend,x.property]
theorem kd (W:Submodule ℝ (H→ℝ))
    (a0:∀ (s:H) (f:H→ℝ),f∈W→ (fun h:H=>f (h*s))∈W)
    {f:H→ℝ} (hf:f∈W):extend H f∈induced H W:=by
  classical
  intro t
  by_cases ht:t∈H
  · let s:H:=⟨t,ht⟩
    have eq:bF H t (extend H f)=fun h=>f (h*s):=by
      funext h
      exact extend_coe H f (h*s)
    rw [eq]
    exact a0 s f hf
  · have eq:bF H t (extend H f)=0:=by
      funext h
      have hnot:h.val*t∉H:=by
        intro hh
        exact ht ((H.mul_mem_cancel_left h.property).mp hh)
      simp [bF,extend,hnot]
    rw [eq]
    exact W.zero_mem
theorem jo (W:Submodule ℝ (H→ℝ)) (hW:W≠ ⊥)
    (a0:∀ (s:H) (f:H→ℝ),f∈W→ (fun h:H=>f (h*s))∈W):
    induced H W≠ ⊥ :=by
  intro zero
  apply hW (eq_bot_iff.mpr ?_)
  intro f hf
  have hh:=kd H W a0 hf
  rw [zero,Submodule.mem_bot] at hh
  rw [Submodule.mem_bot]
  funext x
  simpa using congrFun hh x.val
noncomputable def kk (W:Submodule ℝ (H→ℝ)) (s:G):
    induced H W→ₗ[ℝ] W×W where
  toFun f:=(⟨bF H 1 f.val,f.property 1⟩,⟨bF H s f.val,f.property s⟩)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem ip (W:Submodule ℝ (H→ℝ)) (s:G)
    (cover:∀g:G,g∈H∨g*s⁻¹∈H):Function.Injective (kk H W s):=by
  intro f b eq
  apply Subtype.ext
  funext g
  rcases cover g with h | h
  · have hh:=congrArg (fun p:W×W=>p.1.val ⟨g,h⟩) eq
    change f.val (g*1)=b.val (g*1) at hh
    simpa only [mul_one] using hh
  · have hh:=congrArg (fun p:W×W=>p.2.val ⟨g*s⁻¹,h⟩) eq
    change f.val ((g*s⁻¹)*s)=b.val ((g*s⁻¹)*s) at hh
    simpa only [inv_mul_cancel_right] using hh
theorem jW [Fintype G] (W:Submodule ℝ (H→ℝ)) (s:G)
    (cover:∀g:G,g∈H∨g*s⁻¹∈H):
    Module.finrank ℝ (induced H W)≤2*Module.finrank ℝ W:=by
  have b:=LinearMap.finrank_le_finrank_of_injective (ip H W s cover)
  rw [Module.finrank_prod] at b
  omega
theorem jj {X:Type*} [MulAction G X] [DecidableEq X] [Fintype H]
    (W:Submodule ℝ (H→ℝ))
    (a0:∀f∈W,∀i j:X,(∑h:H,if h.val•i=j then f h else 0)=0)
    {F:G→ℝ} (hF:F∈induced H W) (r:G) (i j:X):
    (∑h:H,if (h.val*r)•i=j then F (h.val*r) else 0)=0:=by
  simpa only [mul_smul,bF] using a0 (bF H r F) (hF r) (r•i) j
theorem iM {X:Type*} [Fintype X] [DecidableEq X] (s:Equiv.Perm X)
    (hs:Equiv.Perm.sign s=-1) (g:Equiv.Perm X):
    g∈alternatingGroup X∨g*s⁻¹∈alternatingGroup X:=by
  by_cases hg:Equiv.Perm.sign g=1
  · exact Or.inl (Equiv.Perm.mem_alternatingGroup.mpr hg)
  · right
    have hg':=Int.units_eq_one_or (Equiv.Perm.sign g)
    rw [Equiv.Perm.mem_alternatingGroup,map_mul,map_inv,hs,hg'.resolve_left hg]
    norm_num
end OMA.aO
open Finset
open scoped Classical
namespace OMA.aO
section Cosets
variable {G:Type*} [Group G] [Fintype G] (H:Subgroup G) [Fintype H] [DecidablePred (· ∈H)]
theorem iL (r:G) (f:G→ℝ):
    (∑g:G,if g*r⁻¹∈H then f g else 0)=∑h:H,f (h.val*r):=by
  classical
  calc
    _=∑k:G,if k∈H then f (k*r) else 0:=by
      simpa using (Equiv.sum_comp (Equiv.mulRight r) (fun g=>if g*r⁻¹∈H then f g else 0)).symm
    _=_:=by
      rw [←Fintype.sum_subtype_add_sum_subtype (· ∈H) (fun k:G=>if k∈H then f (k*r) else 0)]
      have hz: (∑k: {x:G//x∉H},if k.val∈H then f (k.val*r) else 0)=0:=
        Finset.sum_eq_zero (fun k _=>if_neg k.property)
      rw [hz,add_zero]
      exact Finset.sum_congr (by ext;simp) (fun k _=>if_pos k.property)
end Cosets
variable {X:Type*} [Fintype X] [DecidableEq X]
theorem dd (F:Equiv.Perm X→ℝ)
    (a0:∀ (r:Equiv.Perm X) (i j:X),
      (∑h:alternatingGroup X,if ((h.val*r) i=j) then F (h.val*r) else 0)=0)
    (ε:ℤˣ) (i j:X):
    (∑g:Equiv.Perm X,if Equiv.Perm.sign g=ε∧g i=j then F g else 0)=0:=by
  classical
  by_cases hr:∃r:Equiv.Perm X,Equiv.Perm.sign r=ε
  · obtain ⟨r,rfl⟩:=hr
    calc
      _=∑g:Equiv.Perm X,if g*r⁻¹∈alternatingGroup X then (if g i=j then F g else 0) else 0:=by
        apply Finset.sum_congr rfl
        intro g _
        have test:g*r⁻¹∈alternatingGroup X↔Equiv.Perm.sign g=Equiv.Perm.sign r:=by
          simp only [Equiv.Perm.mem_alternatingGroup,map_mul,map_inv,mul_inv_eq_one]
        by_cases hg:Equiv.Perm.sign g=Equiv.Perm.sign r<;>simp [test,hg]
      _=_:=(iL (alternatingGroup X) r (fun g=>if g i=j then F g else 0)).trans (a0 r i j)
  · exact Finset.sum_eq_zero fun g _=>if_neg fun hg=>hr ⟨g,hg.1⟩
theorem kG (F:Equiv.Perm X→ℝ)
    (a0:∀ (r:Equiv.Perm X) (i j:X),
      (∑h:alternatingGroup X,if ((h.val*r) i=j) then F (h.val*r) else 0)=0)
    (b:Bool) (i j:X):
    (∑g:Equiv.Perm X,if (g∈alternatingGroup X↔b=true)∧g i=j then F g else 0)=0:=by
  classical
  cases b with
  | true=>simpa using dd F a0 1 i j
  | false=>
    have aH (g:Equiv.Perm X):g∉alternatingGroup X↔Equiv.Perm.sign g=-1:=by
      rw [Equiv.Perm.mem_alternatingGroup]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h<;>simp [h]
    have key (g:Equiv.Perm X): (g∈alternatingGroup X↔false=true)↔Equiv.Perm.sign g=-1:=by
      simpa only [Bool.false_eq_true,iff_false] using aH g
    simp_rw [key]
    exact dd F a0 (-1) i j
end OMA.aO
namespace OMA.aO
open Finset Equiv
variable {X:Type*} [Fintype X] [DecidableEq X]
theorem j3 (a b:X) (hab:a≠b)
    (W:Submodule ℝ (alternatingGroup X→ℝ)) (hW:W≠ ⊥)
    (a0:∀ (t:alternatingGroup X) (f:alternatingGroup X→ℝ),f∈W→
      (fun h=>f (h*t))∈W)
    (aa:∀f∈W,∀i j:X,
      (∑h:alternatingGroup X,if h.val i=j then f h else 0)=0):
    ∃V:Submodule ℝ (Equiv.Perm X→ℝ),V≠ ⊥ ∧
      (∀ (t:Equiv.Perm X) (f:Equiv.Perm X→ℝ),f∈V→ (fun g=>f (g*t))∈V)∧
      (∀f∈V,∀ (ε:ℤˣ) (i j:X),
        (∑g:Equiv.Perm X,if Equiv.Perm.sign g=ε∧g i=j then f g else 0)=0)∧
      Module.finrank ℝ V≤2*Module.finrank ℝ W:=by
  classical
  let H:=alternatingGroup X
  refine ⟨induced H W,jo H W hW a0,fun t f hf=>right_mem H W hf t, ?_, ?_⟩
  · intro f hf ε i j
    apply dd f _ ε i j
    intro r u v
    exact jj H W aa hf r u v
  · exact jW H W (Equiv.swap a b) (iM _ (Equiv.Perm.sign_swap hab))
theorem fQ (a b:X) (hab:a≠b) (d:ℕ)
    (symmetric:∀V:Submodule ℝ (Equiv.Perm X→ℝ),V≠ ⊥ →
      (∀ (t:Equiv.Perm X) (f:Equiv.Perm X→ℝ),f∈V→ (fun g=>f (g*t))∈V)→
      (∀f∈V,∀ (ε:ℤˣ) (i j:X),
        (∑g:Equiv.Perm X,if Equiv.Perm.sign g=ε∧g i=j then f g else 0)=0)→
      d≤Module.finrank ℝ V)
    (W:Submodule ℝ (alternatingGroup X→ℝ)) (hW:W≠ ⊥)
    (a0:∀ (t:alternatingGroup X) (f:alternatingGroup X→ℝ),f∈W→
      (fun h=>f (h*t))∈W)
    (aa:∀f∈W,∀i j:X,
      (∑h:alternatingGroup X,if h.val i=j then f h else 0)=0):
    d≤2*Module.finrank ℝ W:=by
  obtain ⟨V,hV,hs,hm,hd⟩:=j3 a b hab W hW a0 aa
  exact (symmetric V hV hs hm).trans hd
end OMA.aO
end
section
namespace OMA.aO
def f1 (m:ℕ):Fin m≃ ((Fin (m/2)×Bool)⊕Fin (m%2)):=
  let pairs:Fin ((m/2)*2)≃ (Fin (m/2)×Bool):=
    finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv)
  let a0:m=(m/2)*2+m%2:=by omega
  ((finCongr a0).trans finSumFinEquiv.symm).trans (pairs.sumCongr (Equiv.refl _))
theorem kK (m:ℕ):Fintype.card ((Fin (m/2)×Bool)⊕Fin (m%2))=m:=by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (f1 m)).symm
theorem fP {m:ℕ} (hm:8≤ m):m^2≤16* (m/2).choose 2:=by
  let k:=m/2
  have hk:4≤k:=by dsimp [k];omega
  have a0:m≤2*k+1:=by dsimp [k];omega
  calc
    m^2≤ (2*k+1)^2:=Nat.pow_le_pow_left a0 2
    _≤16*k.choose 2:=by
      obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le hk
      rw [hq]
      have hf: (4+q)*(3+q)≤2*(4+q).choose 2+1:=by
        rw [Nat.choose_two_right,show 4+q-1=3+q by omega]
        omega
      nlinarith only [hf,Nat.zero_le q,Nat.zero_le (q*q)]
end OMA.aO
end
section
namespace OMA.aO
open Equiv Finset
theorem fU {m:ℕ} (hm:8≤ m)
    (a0:cw ((Fin (m/2)×Bool)⊕Fin (m%2)) ((m/2).choose 2))
    (W:Submodule ℝ (alternatingGroup (Fin m)→ℝ)) (hW:W≠ ⊥)
    (aa:∀ (t:alternatingGroup (Fin m)) (f:alternatingGroup (Fin m)→ℝ),
      f∈W→ (fun h=>f (h*t))∈W)
    (ab:∀f∈W,∀i j:Fin m,(∑h:alternatingGroup (Fin m),
      if h.val i=j then f h else 0)=0):
    m^2≤32*Module.finrank ℝ W:=by
  let a:Fin m:=⟨0,by omega⟩
  let b:Fin m:=⟨1,by omega⟩
  have hab:a≠b:=by intro h;have :=congrArg Fin.val h;simp [a,b] at this
  have floor:=gN (f1 m) _ a0
  have lower:=fQ a b hab _ floor W hW aa ab
  have af:=fP hm
  omega
end OMA.aO
end
section
open Equiv Finset
namespace OMA.aq
theorem dR {m:ℕ} (hm:10≤ m)
    (W:Submodule ℝ (alternatingGroup (Fin m)→ℝ)) (hW:W≠ ⊥)
    (a0:∀ (t:alternatingGroup (Fin m)) (f:alternatingGroup (Fin m)→ℝ),
      f∈W→ (fun h=>f (h*t))∈W)
    (aa:∀f∈W,∀i j:Fin m,(∑h:alternatingGroup (Fin m),
      if h.val i=j then f h else 0)=0):
    m^2≤32*Module.finrank ℝ W:=by
  apply OMA.aO.fU (by omega :8≤ m) _ W hW a0 aa
  simpa only [Fintype.card_fin] using
    gx (Fin (m/2)) (Fin (m%2))
      (by simp only [Fintype.card_fin];omega)
end OMA.aq
end
section
section
section
namespace OMA.bo
open scoped Classical
private theorem cm {G X:Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (x y:X):
    Fintype.card X* {g:G | g•x=y}.ncard=Fintype.card G:=by
  classical
  let F (v:X):={g:G//g•x=v}
  have eq (v:X):Fintype.card (F v)=Fintype.card (F y):=by
    obtain ⟨b,hb⟩:=MulAction.exists_smul_eq G v y
    exact Fintype.card_congr {
      toFun:=fun g=> ⟨b*g.1,by rw [mul_smul,g.2,hb]⟩
      invFun:=fun g=> ⟨b⁻¹*g.1,by rw [mul_smul,g.2,←hb,inv_smul_smul]⟩
      left_inv:=fun g=>Subtype.ext (inv_mul_cancel_left b g.1)
      right_inv:=fun g=>Subtype.ext (mul_inv_cancel_left b g.1)}
  have hsum:=Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g:G=>g•x))
  rw [Fintype.card_sigma] at hsum
  change (∑v:X,Fintype.card (F v))=_ at hsum
  have ey:Fintype.card (F y)={g:G | g•x=y}.ncard:=Set.fintypeCard_eq_ncard _
  simpa only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ey] using hsum
private def pair {m:ℕ} (i k:Fin m) (h:i≠k):Fin 2↪Fin m where
  toFun:= ![i,k]
  inj':=by intro a b e;fin_cases a<;>fin_cases b<;>simp_all
theorem fj {m:ℕ} (i j:Fin m):
    m* {σ:Equiv.Perm (Fin m) | σ i=j}.ncard=m.factorial:=by
  simpa only [Fintype.card_fin,Fintype.card_perm,Equiv.Perm.smul_def] using
    cm (G:=Equiv.Perm (Fin m)) i j
theorem fo {m:ℕ} (i k j l:Fin m) (a0:i≠k) (aa:j≠l):
    (m*(m-1))* {σ:Equiv.Perm (Fin m) | σ i=j∧σ k=l}.ncard=m.factorial:=by
  let :MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin m)) (Fin m) 2:=
    Equiv.Perm.isMultiplyPretransitive _ _
  have lift: {σ:Equiv.Perm (Fin m) | σ•pair i k a0=pair j l aa}=
      {σ:Equiv.Perm (Fin m) | σ i=j∧σ k=l}:=by
    ext σ
    constructor
    · intro h
      exact ⟨DFunLike.congr_fun h (0:Fin 2),DFunLike.congr_fun h (1:Fin 2)⟩
    · rintro ⟨h₁,h₂⟩
      apply Function.Embedding.ext
      intro v
      fin_cases v
      · exact h₁
      · exact h₂
  have h:=cm (G:=Equiv.Perm (Fin m)) (pair i k a0) (pair j l aa)
  rw [lift,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_perm,Fintype.card_fin,Nat.descFactorial_succ,Nat.descFactorial_one] at h
  simpa only [mul_comm (m-1) m] using h
theorem dy {m:ℕ} (i j:Fin m):
    {σ:Equiv.Perm (Fin m) | σ i=j}.ncard=(m-1).factorial:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (n:=m) (by have :=i.isLt;omega)
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ m)
  simpa [Nat.factorial_succ] using fj i j
theorem dB {m:ℕ} (i k j l:Fin m) (a0:i≠k) (aa:j≠l):
    {σ:Equiv.Perm (Fin m) | σ i=j∧σ k=l}.ncard=(m-2).factorial:=by
  have hm:2≤ m:=by
    by_contra! h
    apply a0
    apply Fin.ext
    have :=i.isLt
    have :=k.isLt
    omega
  obtain ⟨n,rfl⟩:∃n,m=n+2:=⟨m-2,by omega⟩
  have h:=fo i k j l a0 aa
  apply Nat.eq_of_mul_eq_mul_left (by positivity :0< (n+2)*(n+1))
  simpa [Nat.factorial_succ,Nat.mul_assoc] using h
end OMA.bo
end
section
namespace OMA.aR
open Finset
noncomputable def aE {m:ℕ} (f:Equiv.Perm (Fin m)→ℝ) (i j:Fin m):ℝ:=
  ∑σ,if σ i=j then f σ else 0
noncomputable def bs {m:ℕ} (f:Equiv.Perm (Fin m)→ℝ) (i j:Fin m):ℝ:=
  aE f i j- (∑σ,f σ)/ (m:ℝ)
theorem f4 {m:ℕ} (f:Equiv.Perm (Fin m)→ℝ) (i:Fin m):
    ∑j,aE f i j=∑σ,f σ:=by
  classical
  unfold aE
  rw [Finset.sum_comm]
  simp
theorem jR {m:ℕ} (f:Equiv.Perm (Fin m)→ℝ) (j:Fin m):
    ∑i,aE f i j=∑σ,f σ:=by
  classical
  unfold aE
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [←σ.eq_symm_apply]
theorem fa {m:ℕ} (f:Equiv.Perm (Fin m)→ℝ) (hm:0< m) (i:Fin m):
    ∑j,bs f i j=0:=by
  simp only [bs,Finset.sum_sub_distrib,f4,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hm.ne']
  ring
theorem f9 {m:ℕ} (f:Equiv.Perm (Fin m)→ℝ) (hm:0< m) (j:Fin m):
    ∑i,bs f i j=0:=by
  simp only [bs,Finset.sum_sub_distrib,jR,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hm.ne']
  ring
theorem jt {m:ℕ} (c:Fin m→Fin m→ℝ) (row:∀i,∑j,c i j=0)
    (col:∀j,∑i,c i j=0) (i j:Fin m):
    ∑k∈Finset.univ.erase i,∑l∈Finset.univ.erase j,c k l=c i j:=by
  classical
  have a0 (k:Fin m):∑l∈Finset.univ.erase j,c k l=-c k j:=by
    have h:=Finset.sum_erase_add Finset.univ (c k) (Finset.mem_univ j)
    rw [row] at h
    linarith
  simp_rw [a0,Finset.sum_neg_distrib]
  have h:=Finset.sum_erase_add Finset.univ (fun k=>c k j) (Finset.mem_univ i)
  rw [col] at h
  linarith
end OMA.aR
end
section
namespace OMA.aR
open scoped Classical
noncomputable def indicator {m:ℕ} (A:Set (alternatingGroup (Fin m)))
    (σ:Equiv.Perm (Fin m)):ℝ:=
  if σ∈Subtype.val '' A then 1 else 0
theorem bB {m:ℕ} (A:Set (alternatingGroup (Fin m))):
    (∑σ,indicator A σ)=(A.ncard:ℝ):=by
  classical
  unfold indicator
  rw [Finset.sum_boole,Set.filter_mem_univ_eq_toFinset,←Set.ncard_eq_toFinset_card',
    Set.ncard_image_of_injective _ Subtype.val_injective]
theorem jf {m:ℕ} (A:Set (alternatingGroup (Fin m))):
    (∑σ,(indicator A σ)^2)=(A.ncard:ℝ):=by
  rw [←bB]
  apply Finset.sum_congr rfl
  intro σ _
  unfold indicator
  split<;>norm_num
theorem cB {m:ℕ} (A:Set (alternatingGroup (Fin m))) (i j:Fin m):
    (∑σ,if σ i=j then indicator A σ else 0)=({g∈A | g.val i=j}.ncard:ℝ):=by
  rw [←bB]
  apply Finset.sum_congr rfl
  intro σ _
  unfold indicator
  have h:σ∈Subtype.val '' {g∈A | g.val i=j}↔σ i=j∧σ∈Subtype.val '' A:=by
    constructor
    · rintro ⟨g,⟨ha,he⟩,rfl⟩
      exact ⟨he,g,ha,rfl⟩
    · rintro ⟨he,g,ha,rfl⟩
      exact ⟨g,⟨ha,he⟩,rfl⟩
  by_cases he:σ i=j<;>simp [he,h]
theorem dK (m:ℕ) (hm:2≤ m):
    (((m-1).factorial:ℝ)+ (m-2).factorial)=(m.factorial:ℝ)/ ((m:ℝ)-1):=by
  obtain ⟨n,rfl⟩:∃n,m=n+2:=⟨m-2,by omega⟩
  simp only [Nat.add_sub_cancel,show ∀n:ℕ,n+2-1=n+1 by omega,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  have hn:0≤ (n:ℝ):=by positivity
  apply (eq_div_iff (by linarith)).2
  ring
theorem cx (m:ℕ) (hm:2≤ m) (a b:ℝ):
    (((m-1).factorial:ℝ)+ (m-2).factorial)*
      (((m:ℝ)-1)/m* (a/ (m-1).factorial-b/m.factorial))=a-b/m:=by
  rw [dK m hm]
  have aa: (0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
  have ab: (1:ℝ)< m:=by exact_mod_cast (show 1< m by omega)
  have hf: (m.factorial:ℝ)=(m:ℝ)* (m-1).factorial:=by
    have h:m.factorial=m* (m-1).factorial:=by
      cases m with
      | zero=>omega
      | succ k=>simp [Nat.factorial_succ]
    exact_mod_cast h
  rw [hf]
  have a0: (0:ℝ)< (m-1).factorial:=by positivity
  field_simp [aa.ne',a0.ne',(sub_pos.mpr ab).ne']
end OMA.aR
end
section
open Finset
namespace OMA.aR
def au {m:ℕ} (c:Fin m→Fin m→ℝ) (σ:Equiv.Perm (Fin m)):ℝ:=
  ∑i,c i (σ i)
theorem dA {m:ℕ} (c:Fin m→Fin m→ℝ) (f:Equiv.Perm (Fin m)→ℝ):
    ∑σ,au c σ*f σ=
      ∑i,∑j,c i j* (∑σ:Equiv.Perm (Fin m),if σ i=j then f σ else 0):=by
  classical
  unfold au
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [mul_ite]
theorem iI {m:ℕ} (f:Equiv.Perm (Fin m)→ℝ) (c:Fin m→Fin m→ℝ)
    (a0 z:ℝ) (row:∀i,∑j,c i j=0)
    (data:∀i j,(∑σ:Equiv.Perm (Fin m),if σ i=j then f σ else 0)=a0*c i j+z)
    (projection:∀i j,(∑σ:Equiv.Perm (Fin m),if σ i=j then au c σ else 0)=a0*c i j):
    a0* (∑i,∑j,(c i j)^2)≤∑σ,(f σ)^2:=by
  classical
  let g:=au c
  have aa:∑i,∑j,c i j*(a0*c i j)=a0* (∑i,∑j,(c i j)^2):=by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have cross:∑σ,g σ*f σ=a0* (∑i,∑j,(c i j)^2):=by
    rw [dA]
    have hz (i:Fin m):∑j,c i j*z=0:=by rw [←sum_mul,row,zero_mul]
    simp only [data,mul_add,sum_add_distrib,hz,add_zero]
    exact aa
  have diagonal:∑σ,(g σ)^2=a0* (∑i,∑j,(c i j)^2):=by
    change (∑σ,(au c σ)^2)=_
    simp only [sq]
    rw [dA c (au c)]
    simp_rw [projection]
    simpa only [sq] using aa
  have pos:0≤∑σ,(f σ-g σ)^2:=sum_nonneg fun _ _=>sq_nonneg _
  simp_rw [show ∀σ,(f σ-g σ)^2=(f σ)^2-2*(g σ*f σ)+ (g σ)^2 by intro σ;ring,
    sum_add_distrib,sum_sub_distrib,←mul_sum] at pos
  rw [cross,diagonal] at pos
  linarith
theorem gd {m:ℕ} (c:Fin m→Fin m→ℝ) (i j:Fin m):
    (∑σ:Equiv.Perm (Fin m),if σ i=j then au c σ else 0)=
      ∑k,∑l,c k l* (({σ:Equiv.Perm (Fin m) | σ i=j∧σ k=l}.ncard:ℕ):ℝ):=by
  classical
  have h:=dA c (fun σ:Equiv.Perm (Fin m)=>if σ i=j then (1:ℝ) else 0)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro σ _
    by_cases e:σ i=j<;>simp [e]
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    rw [Set.ncard_eq_toFinset_card']
    have hf: ({σ:Equiv.Perm (Fin m) | σ i=j∧σ k=l}.toFinset)=
        Finset.univ.filter (fun σ:Equiv.Perm (Fin m)=>σ i=j∧σ k=l):=by ext σ;simp
    rw [hf,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases ei:σ i=j<;>by_cases ek:σ k=l<;>simp [ei,ek]
end OMA.aR
end
section
open Finset
namespace OMA.aR
theorem cC {m:ℕ} (c:Fin m→Fin m→ℝ)
    (row:∀i,∑j,c i j=0) (col:∀j,∑i,c i j=0) (i j:Fin m):
    (∑σ:Equiv.Perm (Fin m),if σ i=j then au c σ else 0)=
      (((m-1).factorial:ℝ)+(m-2).factorial)*c i j:=by
  classical
  rw [gd]
  let F (k l:Fin m):ℝ:=({σ:Equiv.Perm (Fin m) | σ i=j∧σ k=l}.ncard:ℕ)
  change ∑k,∑l,c k l*F k l=_
  have diag:F i j=(m-1).factorial:=by
    simp only [F,and_self]
    exact_mod_cast OMA.bo.dy i j
  have ab {l} (h:l≠j):F i l=0:=by
    have hz: {σ:Equiv.Perm (Fin m) | σ i=j∧σ i=l}= ∅ :=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro σ ⟨hj,hl⟩
      exact h (hl.symm.trans hj)
    simp [F,hz]
  have aa {k} (h:k≠i):F k j=0:=by
    have hz: {σ:Equiv.Perm (Fin m) | σ i=j∧σ k=j}= ∅ :=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro σ ⟨hi,hk⟩
      exact h (σ.injective (hk.trans hi.symm))
    simp [F,hz]
  have other {k l} (hk:k≠i) (hl:l≠j):F k l=(m-2).factorial:=by
    dsimp [F]
    exact_mod_cast OMA.bo.dB i k j l hk.symm hl.symm
  rw [←Finset.add_sum_erase _ (fun k=>∑l,c k l*F k l) (Finset.mem_univ i)]
  have fst: (∑l,c i l*F i l)=c i j* (m-1).factorial:=by
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ j),diag]
    rw [Finset.sum_eq_zero (fun l hl=>by rw [ab (Finset.ne_of_mem_erase hl),mul_zero]),add_zero]
  have af: (∑k∈univ.erase i,∑l,c k l*F k l)=c i j* (m-2).factorial:=by
    calc
      _=∑k∈univ.erase i,∑l∈univ.erase j,c k l* (m-2).factorial:=by
        apply Finset.sum_congr rfl
        intro k hk
        have a0:=Finset.ne_of_mem_erase hk
        rw [←Finset.add_sum_erase _ _ (Finset.mem_univ j),aa a0,mul_zero,zero_add]
        apply Finset.sum_congr rfl
        intro l hl
        rw [other a0 (Finset.ne_of_mem_erase hl)]
      _=_:=by rw [←jt c row col i j];simp only [Finset.sum_mul]
  rw [fst,af]
  ring
end OMA.aR
end
section
namespace OMA.aR
noncomputable def a9 {m:ℕ} (A:Set (alternatingGroup (Fin m))) (i j:Fin m):ℝ:=
  ((m:ℝ)-1)/m* ((({g∈A | g.val i=j}.ncard:ℕ):ℝ)/ (m-1).factorial- (A.ncard:ℝ)/m.factorial)
theorem dV {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m))):
    (∑i,∑j,(a9 A i j)^2)≤ ((m:ℝ)-1)* ((A.ncard:ℝ)/m.factorial):=by
  classical
  let f:=indicator A
  let a0:ℝ:=(m-1).factorial+ ((m-2).factorial:ℝ)
  have hg:0<a0:=by unfold a0;positivity
  have ab (i j:Fin m):a0*a9 A i j=bs f i j:=by
    dsimp only [a0,a9,bs,aE,f]
    rw [cB,bB]
    apply cx m hm
  have row (i:Fin m):∑j,a9 A i j=0:=by
    suffices a0* (∑j,a9 A i j)=0 from (mul_eq_zero.mp this).resolve_left hg.ne'
    simp_rw [Finset.mul_sum,ab]
    exact fa f (by omega) i
  have col (j:Fin m):∑i,a9 A i j=0:=by
    suffices a0* (∑i,a9 A i j)=0 from (mul_eq_zero.mp this).resolve_left hg.ne'
    simp_rw [Finset.mul_sum,ab]
    exact f9 f (by omega) j
  have af (i j:Fin m): (∑σ:Equiv.Perm (Fin m),if σ i=j then f σ else 0)=
      a0*a9 A i j+ (∑σ,f σ)/ (m:ℝ):=by
    change aE f i j=_
    rw [ab]
    simp [bs]
  have projection (i j:Fin m):=cC (a9 A) row col i j
  have aa:=iI f (a9 A) a0 ((∑σ,f σ)/ (m:ℝ)) row af projection
  change a0* (∑i,∑j,a9 A i j^2)≤∑σ,indicator A σ^2 at aa
  rw [jf] at aa
  have an: (0:ℝ)< m.factorial:=by positivity
  have ar:0< (m:ℝ)-1:=sub_pos.mpr (by exact_mod_cast (show 1< m by omega))
  have identity: ((m:ℝ)-1)*a0=m.factorial:=by
    dsimp only [a0]
    rw [dK m hm]
    field_simp
  have result:=mul_le_mul_of_nonneg_left aa ar.le
  rw [←mul_assoc,identity] at result
  rw [←mul_div_assoc,le_div_iff₀ an,mul_comm]
  exact result
end OMA.aR
end
end
namespace OMA.ax
noncomputable def a1 {m:ℕ} (A:Set (alternatingGroup (Fin m))):ℝ:=
  (A.ncard:ℝ)/m.factorial
noncomputable def b9 {m:ℕ} (A B D:Set (alternatingGroup (Fin m))):ℝ:=
  (({p:alternatingGroup (Fin m)×alternatingGroup (Fin m) |
    p.1∈A∧p.2∈B∧p.1*p.2∈D}.ncard:ℕ):ℝ)/ (m.factorial:ℝ)^2
noncomputable def ah {m:ℕ} (A:Set (alternatingGroup (Fin m)))
    (i j:Fin m):ℝ:=
  ((m:ℝ)-1)/m* ((({g∈A | g.val i=j}.ncard:ℕ):ℝ)/ (m-1).factorial-a1 A)
noncomputable def aU {m:ℕ} (A B D:Set (alternatingGroup (Fin m))):ℝ:=
  (∑i:Fin m,∑j:Fin m,∑l:Fin m,
      ah B i l*ah A l j*ah D i j)/ ((m:ℝ)-1)^2
end OMA.ax
section
open Finset
open OMA.aR
namespace OMA.aQ
theorem f6 {m:ℕ} (f:Equiv.Perm (Fin m)→ℝ) (i:Fin m) (h:Fin m→ℝ):
    (∑σ,f σ*h (σ i))=∑j,aE f i j*h j:=by
  classical
  simp only [aE,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp [ite_mul]
theorem cY {m:ℕ} (f g:Equiv.Perm (Fin m)→ℝ)
    (d:Fin m→Fin m→ℝ):
    (∑σ,∑τ,f σ*g τ*au d (σ*τ))=
      ∑i,∑l,∑j,aE g i l*aE f l j*d i j:=by
  classical
  have inner (σ:Equiv.Perm (Fin m)):
      (∑τ,f σ*g τ*au d (σ*τ))=
        ∑i,∑l,f σ* (aE g i l*d i (σ l)):=by
    calc
      _=∑τ,∑i,f σ* (g τ*d i (σ (τ i))):=by
        simp only [au,Equiv.Perm.mul_apply,Finset.mul_sum,mul_assoc]
      _=∑i,f σ* (∑τ,g τ*d i (σ (τ i))):=by
        rw [sum_comm];simp only [mul_sum]
      _=_:=by
        apply sum_congr rfl
        intro i _
        rw [f6 g i (fun l=>d i (σ l)),mul_sum]
  simp only [inner]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  calc
    _=aE g i l* (∑σ,f σ*d i (σ l)):=by
      simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro σ _
      ring
    _=_:=by rw [f6 f l (d i)];simp only [mul_sum,mul_assoc]
theorem bG {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m))):
    (∀i,∑j,a9 A i j=0)∧ (∀j,∑i,a9 A i j=0):=by
  classical
  let G:ℝ:=(m-1).factorial+ ((m-2).factorial:ℝ)
  have hg:0<G:=by unfold G;positivity
  have rescale (i j:Fin m):G*a9 A i j=bs (indicator A) i j:=by
    dsimp only [G,a9,bs,aE]
    rw [cB,bB]
    apply cx m hm
  constructor
  · intro i
    apply (mul_eq_zero.mp ?_).resolve_left hg.ne'
    simp_rw [Finset.mul_sum,rescale]
    exact fa _ (by omega) i
  · intro j
    apply (mul_eq_zero.mp ?_).resolve_left hg.ne'
    simp_rw [Finset.mul_sum,rescale]
    exact f9 _ (by omega) j
theorem iV {m:ℕ} (hm:2≤ m)
    (A B D:Set (alternatingGroup (Fin m))):
    (∑σ:Equiv.Perm (Fin m),∑τ:Equiv.Perm (Fin m),au (a9 A) σ*
      au (a9 B) τ*au (a9 D) (σ*τ))/ (m.factorial:ℝ)^2=
    (∑i:Fin m,∑j:Fin m,∑l:Fin m,
      a9 B i l*a9 A l j*a9 D i j)/ ((m:ℝ)-1)^2:=by
  classical
  let G:ℝ:=(m-1).factorial+ ((m-2).factorial:ℝ)
  have ag (S:Set (alternatingGroup (Fin m))) (i j:Fin m):
      aE (au (a9 S)) i j=G*a9 S i j:=
    cC _ (bG hm S).1 (bG hm S).2 i j
  have a0: (∑i:Fin m,∑l:Fin m,∑j:Fin m,
      (G*a9 B i l)* (G*a9 A l j)*a9 D i j)=
    G^2* (∑i:Fin m,∑j:Fin m,∑l:Fin m,
      a9 B i l*a9 A l j*a9 D i j):=by
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    ring
  rw [cY]
  simp only [ag]
  rw [a0]
  have h1: (m:ℝ)-1≠0:=by exact ne_of_gt (sub_pos.mpr (by exact_mod_cast (show 1< m by omega)))
  have hF: (m.factorial:ℝ)≠0:=by positivity
  have hG:G=(m.factorial:ℝ)/((m:ℝ)-1):=dK m hm
  rw [hG]
  field_simp
end OMA.aQ
end
section
open Finset
open scoped Classical
open OMA.aR OMA.ax
namespace OMA.aQ
theorem iK {m:ℕ} (hm:2≤ m) (S:Set (alternatingGroup (Fin m))) (i j:Fin m):
    aE (indicator S) i j=aE (au (a9 S)) i j+S.ncard/(m:ℝ):=by
  have hc:=cC (a9 S) (bG hm S).1
    (bG hm S).2 i j
  change aE (au (a9 S)) i j=_ at hc
  rw [hc]
  change (∑σ,if σ i=j then indicator S σ else 0)=_
  rw [cB]
  unfold a9
  rw [cx m hm];ring
theorem jD {m:ℕ} (hm:2≤ m) (A B D:Set (alternatingGroup (Fin m))):
    (∑σ:Equiv.Perm (Fin m),∑τ:Equiv.Perm (Fin m),indicator A σ*indicator B τ*
      au (a9 D) (σ*τ))/ (m.factorial:ℝ)^2=aU A B D:=by
  classical
  change _=(∑i:Fin m,∑j:Fin m,∑l:Fin m,
      a9 B i l*a9 A l j*a9 D i j)/ ((m:ℝ)-1)^2
  rw [←iV hm A B D,cY,cY]
  congr 1
  let X:=aE (au (a9 A))
  let Y:=aE (au (a9 B))
  let T:=a9 D
  let a:ℝ:=A.ncard/ (m:ℝ)
  let b:ℝ:=B.ncard/ (m:ℝ)
  simp only [iK hm]
  change (∑i,∑l,∑j,(Y i l+b)*(X l j+a)*T i j)=_
  have row:∀i,∑j,T i j=0:=(bG hm D).1
  have col:∀j,∑i,T i j=0:=(bG hm D).2
  have aa (i l:Fin m): (∑j,((Y i l+b)*a)*T i j)=0:=by rw [←mul_sum,row,mul_zero]
  have a0: (∑i,∑l,∑j,(b*X l j)*T i j)=0:=by
    rw [sum_comm]
    apply sum_eq_zero
    intro l _
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [←mul_sum,col,mul_zero]
  have expand (i l j:Fin m): (Y i l+b)*(X l j+a)*T i j=
    Y i l*X l j*T i j+(b*X l j)*T i j+((Y i l+b)*a)*T i j:=by ring
  simp only [expand,sum_add_distrib,aa,a0,add_zero]
  rfl
theorem et {m:ℕ} (A:Set (alternatingGroup (Fin m)))
    (f:Equiv.Perm (Fin m)→ℝ): (∑σ,indicator A σ*f σ)=∑a∈A.toFinset,f a.val:=by
  classical
  simp only [indicator,ite_mul,one_mul,zero_mul,←Finset.sum_filter,
    Set.filter_mem_univ_eq_toFinset]
  rw [Set.toFinset_image]
  exact Finset.sum_image (fun _ _ _ _ h=>Subtype.val_injective h)
noncomputable def bD {m:ℕ} (D:Set (alternatingGroup (Fin m)))
    (σ:Equiv.Perm (Fin m)):ℝ:=indicator D σ-2*a1 D-2*au (a9 D) σ
theorem ju {m:ℕ} (A B:Set (alternatingGroup (Fin m)))
    (f:Equiv.Perm (Fin m)→ℝ):
    (∑σ:Equiv.Perm (Fin m),∑τ:Equiv.Perm (Fin m),indicator A σ*indicator B τ*f (σ*τ))=
      ∑a∈A.toFinset,∑b∈B.toFinset,f ((a*b).val):=by
  classical
  simp only [mul_assoc,←Finset.mul_sum]
  rw [et]
  apply sum_congr rfl
  intro a _
  exact et B (fun τ=>f (a.val*τ))
theorem gu {m:ℕ} (A B D:Set (alternatingGroup (Fin m))):
    (∑a∈A.toFinset,∑b∈B.toFinset,indicator D (a*b).val)/ (m.factorial:ℝ)^2=
      b9 A B D:=by
  classical
  unfold b9
  congr 1
  have one (a b:alternatingGroup (Fin m)):indicator D (a*b).val=if a*b∈D then 1 else 0:=by
    have e: (a*b).val∈Subtype.val '' D↔a*b∈D:=by
      constructor
      · rintro ⟨g,hg,eq⟩
        exact (Subtype.val_injective eq)▸hg
      · exact fun h=> ⟨a*b,h,rfl⟩
    simp only [indicator,e]
  simp only [one]
  rw [Set.ncard_eq_toFinset_card']
  let F:=(A.toFinset×ˢ B.toFinset).filter (fun p=>p.1*p.2∈D)
  have he: {p:alternatingGroup (Fin m)×alternatingGroup (Fin m) |
    p.1∈A∧p.2∈B∧p.1*p.2∈D}.toFinset=F:=by
    ext p
    simp [F,and_assoc]
  rw [he]
  simp only [F,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_product]
theorem eO {m:ℕ} (hm:2≤ m) (A B D:Set (alternatingGroup (Fin m))):
    (∑a∈A.toFinset,∑b∈B.toFinset,bD D (a*b).val)/ (m.factorial:ℝ)^2=
    b9 A B D-2*(a1 A*a1 B*a1 D)-2*aU A B D:=by
  classical
  have trace:=jD hm A B D
  rw [ju] at trace
  have count:=gu A B D
  simp only [bD,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [sub_div,mul_div_assoc,count,trace]
  congr 1
  simp only [Finset.sum_const,nsmul_eq_mul,←Set.ncard_eq_toFinset_card']
  unfold a1
  have hp: (m.factorial:ℝ)≠0:=by positivity
  field_simp
end OMA.aQ
end
end
section
open Finset Matrix
namespace OMA.aq
variable {G X:Type*} [Group G] [Fintype G]
def kernel (f:G→ℝ):Matrix G G ℝ:=fun x y=>f (x*y⁻¹)
def energy (f:G→ℝ):ℝ:=∑x,f x^2
theorem jI (f:G→ℝ): (∑x,∑y,(kernel f x y)^2)=(Fintype.card G:ℝ)*energy f:=by
  classical
  have row (x:G): (∑y,(kernel f x y)^2)=energy f:=by
    exact Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft x)) (fun g=>f g^2)
  simp_rw [row]
  simp
theorem gS (f:G→ℝ) (x y t:G):kernel f (x*t) (y*t)=kernel f x y:=by
  simp [kernel,mul_assoc]
def rightTranslate (t:G) (v:G→ℝ):G→ℝ:=fun x=>v (x*t)
theorem en (f v:G→ℝ) (t:G):
    (kernel f).mulVec (rightTranslate t v)=rightTranslate t ((kernel f).mulVec v):=by
  ext x
  change (∑y,kernel f x y*v (y*t))=∑z,kernel f (x*t) z*v z
  calc
    _=∑y,kernel f (x*t) (y*t)*v (y*t):=by simp_rw [gS]
    _=_:=Equiv.sum_comp (Equiv.mulRight t) (fun z=>kernel f (x*t) z*v z)
theorem jg (f:G→ℝ): (kernel f)ᵀ=kernel (fun g=>f g⁻¹):=by
  ext x y
  simp [kernel]
theorem iA (f v:G→ℝ) (t:G):
    ((kernel f)ᵀ*kernel f).mulVec (rightTranslate t v)=
      rightTranslate t (((kernel f)ᵀ*kernel f).mulVec v):=by
  rw [jg,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,
    en,en]
theorem kS (f b d:G→ℝ):
    (∑x,∑y,kernel f x y*b y*d x)=∑y,∑g,f g*b y*d (g*y):=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _=∑g,kernel f (g*y) y*b y*d (g*y):=
      (Equiv.sum_comp (Equiv.mulRight y) (fun z=>kernel f z y*b y*d z)).symm
    _=_:=by simp [kernel,mul_assoc]
section Action
variable [MulAction G X] [DecidableEq X]
def coordinate (i j:X) (g:G):ℝ:=if g•i=j then 1 else 0
theorem eM (f:G→ℝ) (i j:X) (x:G):
    ((kernel f).mulVec (coordinate i j)) x=∑g:G,if g•j=x•i then f g else 0:=by
  classical
  change (∑y,kernel f x y*coordinate i j y)=_
  let e:G≃G:=(Equiv.inv G).trans (Equiv.mulRight x)
  calc
    _=∑g:G,kernel f x (g⁻¹*x)*coordinate i j (g⁻¹*x):=
      (Equiv.sum_comp e (fun y=>kernel f x y*coordinate i j y)).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro g _
      have test: (g⁻¹*x)•i=j↔g•j=x•i:=by
        rw [mul_smul,inv_smul_eq_iff]
        exact eq_comm
      simp [kernel,coordinate,test,mul_assoc]
theorem kF (f:G→ℝ)
    (hf:∀i j:X,(∑g:G,if g•i=j then f g else 0)=0) (i j:X):
    ((kernel f)ᵀ*kernel f).mulVec (coordinate i j)=0:=by
  have h: (kernel f).mulVec (coordinate i j)=0:=by
    funext x
    exact (eM f i j x).trans (hf j (x•i))
  rw [←Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
end Action
end OMA.aq
end
section
open Finset OMA.aq OMA.ax
open scoped Classical
namespace OMA.aQ
theorem du {G:Type*} [Group G] [Fintype G] (A B f:G→ℝ):
    (∑a,∑b,A a*B b*f (a*b))=
      ∑x,∑y,kernel f x y*B y⁻¹*A x:=by
  classical
  apply sum_congr rfl
  intro x _
  calc
    _=∑y,A x*B y⁻¹*f (x*y⁻¹):=(Equiv.sum_comp (Equiv.inv G) _).symm
    _=_:=by
      apply sum_congr rfl
      intro y _
      dsimp [kernel]
      ring
theorem eY {G:Type*} [Group G] [Fintype G] (A B:Set G) (f:G→ℝ):
    (∑a∈A.toFinset,∑b∈B.toFinset,f (a*b))=
      ∑x,∑y,kernel f x y* (if y⁻¹∈B then 1 else 0)* (if x∈A then 1 else 0):=by
  have h:=du (fun x=>if x∈A then 1 else 0) (fun y=>if y∈B then 1 else 0) f
  rw [←h]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    ←Finset.sum_filter,Set.filter_mem_univ_eq_toFinset]
theorem cd {G:Type*} [Fintype G] (A:Set G):
    energy (fun a=>if a∈A then 1 else 0)=(A.ncard:ℝ):=by
  simp only [energy,ite_pow,one_pow,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_boole,
    Set.filter_mem_univ_eq_toFinset,←Set.ncard_eq_toFinset_card']
theorem kI {G:Type*} [Group G] [Fintype G] (B:Set G):
    energy (fun b=>if b⁻¹∈B then 1 else 0)=(B.ncard:ℝ):=by
  rw [←cd B]
  exact Equiv.sum_comp (Equiv.inv G) (fun b=> (if b∈B then (1:ℝ) else 0)^2)
theorem f2 {S F X Y Z m L:ℝ} (hF:0<F) (hm:0< m) (hL:0≤L)
    (hX:0≤X) (hY:0≤Y) (hZ:0≤Z) (h:S^2*m^2≤L^2*F*X*Y*Z):
    |S/F^2| ≤L/m*Real.sqrt ((X/F)*(Y/F)*(Z/F)):=by
  have hp:0≤ (X/F)*(Y/F)*(Z/F):=by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hp]
  calc
    _=(S^2*m^2)/(m^2*F^4):=by field_simp
    _≤ (L^2*F*X*Y*Z)/(m^2*F^4):=div_le_div_of_nonneg_right h (by positivity)
    _=_:=by field_simp
end OMA.aQ
end
section
open Filter Finset OMA.aq OMA.ax
open scoped Classical
namespace OMA.aQ
def dD {m:ℕ} (f:alternatingGroup (Fin m)→ℝ):Prop:=
  ∀i j:Fin m,(∑g:alternatingGroup (Fin m),if g.val i=j then f g else 0)=0
def dI:Prop:=∃L:ℝ,0≤L∧∀ᶠ m:ℕ in atTop,∃d:ℕ,
  (m:ℝ)^2≤L^2* (d:ℝ)∧∀f:alternatingGroup (Fin m)→ℝ,dD f→
  ∀A B:Set (alternatingGroup (Fin m)),
    (∑a∈A.toFinset,∑b∈B.toFinset,f (a*b))^2*d≤
      (Fintype.card (alternatingGroup (Fin m)):ℝ)*energy f*A.ncard*B.ncard
theorem g6 (an:dI)
    (ab:∀ᶠ m:ℕ in atTop,∀D:Set (alternatingGroup (Fin m)),
      dD (fun g:alternatingGroup (Fin m)=>bD D g.val)∧
        energy (fun g:alternatingGroup (Fin m)=>bD D g.val)≤D.ncard):
    OMA.b2.H1:=by
  rcases an with ⟨L,hL,h⟩
  refine ⟨L,hL,?_⟩
  filter_upwards [h,ab,eventually_ge_atTop 2] with m hd ho hm
  obtain ⟨d,aa,af⟩:=hd
  intro A B D
  let f (g:alternatingGroup (Fin m)):=bD D g.val
  let S:=∑a∈A.toFinset,∑b∈B.toFinset,f (a*b)
  obtain ⟨null,ebound⟩:=ho D
  have ar: (Fintype.card (alternatingGroup (Fin m)):ℝ)≤ m.factorial:=by
    have hv:=Fintype.card_le_of_injective (fun g:alternatingGroup (Fin m)=>g.val) Subtype.val_injective
    rw [Fintype.card_perm,Fintype.card_fin] at hv
    exact_mod_cast hv
  have a0:=af f null A B
  change S^2*d≤_ at a0
  have aN:0≤energy f:=Finset.sum_nonneg fun g _=>sq_nonneg (f g)
  have comparison:S^2*(m:ℝ)^2≤L^2*(m.factorial:ℝ)*A.ncard*B.ncard*D.ncard:=calc
    _≤S^2*(L^2*d):=mul_le_mul_of_nonneg_left aa (sq_nonneg _)
    _=L^2*(S^2*d):=by ring
    _≤L^2*((Fintype.card (alternatingGroup (Fin m)):ℝ)*energy f*A.ncard*B.ncard):=
      mul_le_mul_of_nonneg_left a0 (sq_nonneg _)
    _≤L^2*((m.factorial:ℝ)*D.ncard*A.ncard*B.ncard):=by gcongr
    _=_:=by ring
  change |b9 A B D-2*(a1 A*a1 B*a1 D)-2*aU A B D| ≤
    L/m*Real.sqrt (a1 A*a1 B*a1 D)
  rw [←eO hm A B D]
  change |S/(m.factorial:ℝ)^2| ≤_
  exact f2 (by positivity) (by exact_mod_cast (show 0< m by omega)) hL
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) comparison
end OMA.aQ
end
section
namespace OMA.bd
open scoped Classical
private theorem cm {G X:Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (x y:X):
    Fintype.card X* {g:G | g•x=y}.ncard=Fintype.card G:=by
  classical
  let F (v:X):={g:G//g•x=v}
  have eq (v:X):Fintype.card (F v)=Fintype.card (F y):=by
    obtain ⟨b,hb⟩:=MulAction.exists_smul_eq G v y
    exact Fintype.card_congr {
      toFun:=fun g=> ⟨b*g.1,by rw [mul_smul,g.2,hb]⟩
      invFun:=fun g=> ⟨b⁻¹*g.1,by rw [mul_smul,g.2,←hb,inv_smul_smul]⟩
      left_inv:=fun g=>Subtype.ext (inv_mul_cancel_left b g.1)
      right_inv:=fun g=>Subtype.ext (mul_inv_cancel_left b g.1)}
  have hsum:=Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g:G=>g•x))
  rw [Fintype.card_sigma] at hsum
  change (∑v:X,Fintype.card (F v))=_ at hsum
  have ey:Fintype.card (F y)={g:G | g•x=y}.ncard:=Set.fintypeCard_eq_ncard _
  simpa only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ey] using hsum
private def pair {m:ℕ} (i k:Fin m) (h:i≠k):Fin 2↪Fin m where
  toFun:= ![i,k]
  inj':=by intro a b e;fin_cases a<;>fin_cases b<;>simp_all
theorem dM {m:ℕ} (hm:2≤ m):
    2*Fintype.card (alternatingGroup (Fin m))=m.factorial:=by
  haveI:Nontrivial (Fin m):=Fin.nontrivial_iff_two_le.mpr hm
  simpa only [←Nat.card_eq_fintype_card,Nat.card_perm,Nat.card_fin] using
    two_mul_nat_card_alternatingGroup (α:=Fin m)
theorem f7 {m:ℕ} (hm:4≤ m) (i j:Fin m):
    2* ({g:alternatingGroup (Fin m) | g.val i=j}.ncard:ℝ)=(m-1).factorial:=by
  letI:=alternatingGroup.isPretransitive_of_three_le_card (Fin m) (by simpa using (show 3≤ m by omega))
  have u:=cm (G:=alternatingGroup (Fin m)) i j
  change Fintype.card (Fin m)* {g:alternatingGroup (Fin m) | g.val i=j}.ncard=_ at u
  rw [Fintype.card_fin] at u
  have v:=OMA.bo.fj i j
  rw [OMA.bo.dy] at v
  have eq:m* (2* {g:alternatingGroup (Fin m) | g.val i=j}.ncard)=m* (m-1).factorial:=by
    rw [←mul_left_comm,u,dM (by omega),v]
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (show 0< m by omega) eq
theorem jT {m:ℕ} (hm:4≤ m) (i k j l:Fin m) (a0:i≠k) (aa:j≠l):
    2* ({g:alternatingGroup (Fin m) | g.val i=j∧g.val k=l}.ncard:ℝ)=(m-2).factorial:=by
  have nc:Nat.card (Fin m)=m:=by simp
  letI:MulAction.IsMultiplyPretransitive (alternatingGroup (Fin m)) (Fin m) (Nat.card (Fin m)-2):=
    alternatingGroup.isMultiplyPretransitive (Fin m)
  letI:MulAction.IsMultiplyPretransitive (alternatingGroup (Fin m)) (Fin m) 2:=
    MulAction.isMultiplyPretransitive_of_le (n:=Nat.card (Fin m)-2) (by rw [nc];omega) (Nat.sub_le _ _)
  letI af:MulAction.IsPretransitive (alternatingGroup (Fin m)) (Fin 2↪Fin m):=by
    constructor
    intro x y
    obtain ⟨g,hx,hy⟩:=(MulAction.is_two_pretransitive_iff (G:=alternatingGroup (Fin m)) (α:=Fin m)).mp
      (inferInstance:MulAction.IsMultiplyPretransitive (alternatingGroup (Fin m)) (Fin m) 2)
      (x.injective.ne (by decide : (0:Fin 2)≠1))
      (y.injective.ne (by decide : (0:Fin 2)≠1))
    refine ⟨g,Function.Embedding.ext (fun v=> ?_)⟩
    fin_cases v
    · exact hx
    · exact hy
  have lift: {σ:alternatingGroup (Fin m) | σ•pair i k a0=pair j l aa}=
      {σ:alternatingGroup (Fin m) | σ.val i=j∧σ.val k=l}:=by
    ext σ
    constructor
    · intro h
      exact ⟨DFunLike.congr_fun h (0:Fin 2),DFunLike.congr_fun h (1:Fin 2)⟩
    · rintro ⟨h₁,h₂⟩
      apply Function.Embedding.ext
      intro v
      fin_cases v
      · exact h₁
      · exact h₂
  have h:=@cm (alternatingGroup (Fin m)) (Fin 2↪Fin m) _ _ _ _ af (pair i k a0) (pair j l aa)
  have ab:Fintype.card (Fin 2↪Fin m)* {g:alternatingGroup (Fin m) | g.val i=j∧g.val k=l}.ncard=Fintype.card (alternatingGroup (Fin m)):=by
    rw [←lift]
    exact h
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
    Nat.descFactorial_succ,Nat.descFactorial_one] at ab
  have v:=OMA.bo.fo i k j l a0 aa
  rw [OMA.bo.dB i k j l a0 aa] at v
  rw [mul_comm (m-1) m] at ab
  have eq: (m*(m-1))* (2* {g:alternatingGroup (Fin m) | g.val i=j∧g.val k=l}.ncard)=
      (m*(m-1))* (m-2).factorial:=by rw [←mul_left_comm,ab,dM (by omega),v]
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) eq
theorem jx {m:ℕ} (hm:4≤ m) (i k j l:Fin m):
    2* ({g:alternatingGroup (Fin m) | g.val i=j∧g.val k=l}.ncard:ℝ)=
      ({σ:Equiv.Perm (Fin m) | σ i=j∧σ k=l}.ncard:ℝ):=by
  by_cases aa:i=k
  · subst k
    by_cases a0:j=l
    · subst l
      simpa [and_self,OMA.bo.dy] using f7 hm i j
    · have emp {X:Type} (u:X→Fin m): {g:X | u g=j∧u g=l}= ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ h=>a0 (h.1.symm.trans h.2)
      rw [emp (fun g:alternatingGroup (Fin m)=>g.val i),emp (fun σ:Equiv.Perm (Fin m)=>σ i)]
      simp
  · by_cases a0:j=l
    · subst l
      have emp {X:Type} (u:X→Equiv.Perm (Fin m)): {g:X | u g i=j∧u g k=j}= ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun g h=>aa ((u g).injective (h.1.trans h.2.symm))
      rw [emp (fun g:alternatingGroup (Fin m)=>g.val),emp (fun σ:Equiv.Perm (Fin m)=>σ)]
      simp
    · rw [jT hm _ _ _ _ aa a0,OMA.bo.dB _ _ _ _ aa a0]
end OMA.bd
end
section
open Finset OMA.aR
open scoped Classical
namespace OMA.bd
noncomputable def cell {m:ℕ} (f:alternatingGroup (Fin m)→ℝ) (i j:Fin m):ℝ:=
  ∑g,if g.val i=j then f g else 0
noncomputable def bE {m:ℕ} (D:Set (alternatingGroup (Fin m))) (g:alternatingGroup (Fin m)):ℝ:=
  if g∈D then 1 else 0
noncomputable def mass {m:ℕ} (D:Set (alternatingGroup (Fin m))):ℝ:=(D.ncard:ℝ)/m.factorial
noncomputable def residual {m:ℕ} (D:Set (alternatingGroup (Fin m))) (g:alternatingGroup (Fin m)):ℝ:=
  bE D g-2*mass D-2*au (a9 D) g.val
private theorem jS {X:Type*} [Fintype X] (S:Set X) (z:ℝ):
    (∑g,if g∈S then z else 0)=(S.ncard:ℝ)*z:=by
  rw [←sum_filter,Set.filter_mem_univ_eq_toFinset,sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card']
private theorem f5 {X:Type*} [Fintype X] (P:X→Prop) [DecidablePred P] (z:ℝ):
    (∑x,if P x then z else 0)=({x | P x}.ncard:ℝ)*z:=by
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card']
  have eq: (Finset.univ.filter P)={x | P x}.toFinset:=by ext x;simp
  rw [eq]
theorem f8 {m:ℕ} {X:Type*} [Fintype X] (v:X→Equiv.Perm (Fin m))
    (c:Fin m→Fin m→ℝ) (i j:Fin m):
    (∑g:X,if v g i=j then au c (v g) else 0)=
      ∑k,∑l,({g:X | v g i=j∧v g k=l}.ncard:ℝ)*c k l:=by
  classical
  have h (g:X): (if v g i=j then au c (v g) else 0)=
      ∑k,∑l,if v g i=j∧v g k=l then c k l else 0:=by
    by_cases he:v g i=j<;>simp [he,au]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  exact f5 (fun g=>v g i=j∧v g k=l) _
theorem k3 {m:ℕ} (hm:4≤ m) (c:Fin m→Fin m→ℝ) (i j:Fin m):
    2*cell (fun g=>au c g.val) i j=aE (au c) i j:=by
  unfold cell aE
  rw [f8 (fun g:alternatingGroup (Fin m)=>g.val),f8 (fun σ:Equiv.Perm (Fin m)=>σ)]
  simp only [Finset.mul_sum,←mul_assoc,jx hm]
theorem k4 {m:ℕ} (D:Set (alternatingGroup (Fin m))) (i j:Fin m):
    cell (bE D) i j=({g∈D | g.val i=j}.ncard:ℝ):=by
  unfold cell bE
  have eq (g:alternatingGroup (Fin m)):
      (if g.val i=j then (if g∈D then (1:ℝ) else 0) else 0)=
        if g∈ {h∈D | h.val i=j} then 1 else 0:=by
    by_cases p:g∈D<;>simp [p]
  simp_rw [eq]
  rw [Finset.sum_boole,Set.ncard_eq_toFinset_card']
  have fs: (Finset.univ.filter (fun g:alternatingGroup (Fin m)=>g∈ {h∈D | h.val i=j}))=
      {h∈D | h.val i=j}.toFinset:=by ext g;simp
  rw [fs]
theorem kb {m:ℕ} (hm:4≤ m) (D:Set (alternatingGroup (Fin m))) (i j:Fin m):
    2*cell (fun _=>mass D) i j=(D.ncard:ℝ)/m:=by
  unfold cell
  rw [f5 (fun g:alternatingGroup (Fin m)=>g.val i=j) (mass D),←mul_assoc,f7 hm]
  have fac:m.factorial=m* (m-1).factorial:=by cases m<;>simp_all [Nat.factorial_succ]
  have a0: (m:ℝ)≠0:=by exact_mod_cast (show m≠0 by omega)
  unfold mass
  rw [fac,Nat.cast_mul]
  field_simp
theorem cF {m:ℕ} (hm:4≤ m) (D:Set (alternatingGroup (Fin m))) (i j:Fin m):
    cell (residual D) i j=0:=by
  have hL:=k3 hm (a9 D) i j
  have a0:=OMA.aQ.bG (show 2≤ m by omega) D
  change 2*cell _ _ _=∑σ:Equiv.Perm (Fin m),if σ i=j then au (a9 D) σ else 0 at hL
  rw [cC _ a0.1 a0.2 i j] at hL
  change 2*cell _ _ _=(((m-1).factorial:ℝ)+(m-2).factorial)*
    (((m:ℝ)-1)/m* ((({g∈D | g.val i=j}.ncard:ℕ):ℝ)/(m-1).factorial- (D.ncard:ℝ)/m.factorial)) at hL
  rw [cx m (by omega)] at hL
  have aa:cell (residual D) i j=cell (bE D) i j-2*cell (fun _=>mass D) i j-
      2*cell (fun g=>au (a9 D) g.val) i j:=by
    unfold cell residual
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro g _
    by_cases h:g.val i=j<;>simp [h]
  rw [aa,k4,kb hm,hL]
  ring
theorem iX {m:ℕ} (hm:4≤ m) (D:Set (alternatingGroup (Fin m))):
    ∑g,residual D g=0:=by
  let i:Fin m:=⟨0,by omega⟩
  have e: (∑j,cell (residual D) i j)=∑g,residual D g:=by
    unfold cell
    rw [sum_comm]
    simp
  rw [←e]
  simp [cF hm]
theorem iF {m:ℕ} (hm:4≤ m) (D:Set (alternatingGroup (Fin m)))
    (c:Fin m→Fin m→ℝ):∑g,residual D g*au c g.val=0:=by
  have e: (∑g,residual D g*au c g.val)=∑i,∑j,c i j*cell (residual D) i j:=by
    unfold au cell
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    simp [mul_ite,mul_comm]
  rw [e]
  simp [cF hm]
theorem eX {m:ℕ} (hm:4≤ m) (D:Set (alternatingGroup (Fin m))):
    ∑g,(residual D g)^2≤ (D.ncard:ℝ):=by
  let low (g:alternatingGroup (Fin m)):=2*mass D+2*au (a9 D) g.val
  have aa:∑g,residual D g*low g=0:=by
    have e (g:alternatingGroup (Fin m)):residual D g*low g=2*mass D*residual D g+
        2*(residual D g*au (a9 D) g.val):=by dsimp [low];ring
    simp only [e,sum_add_distrib,←mul_sum,iX hm D,iF hm D,mul_zero,add_zero]
  have decomp (g:alternatingGroup (Fin m)): (bE D g)^2=
      residual D g^2+2*(residual D g*low g)+low g^2:=by dsimp [residual,low];ring
  have a0: (∑g,(bE D g)^2)=(D.ncard:ℝ):=by
    simpa [bE,ite_pow] using jS D 1
  have p:=Finset.sum_nonneg (s:=Finset.univ) fun g _=>sq_nonneg (low g)
  simp only [decomp,sum_add_distrib,←mul_sum,aa,mul_zero,add_zero] at a0
  linarith
end OMA.bd
end
section
open Filter OMA.aq OMA.ax OMA.bd
open scoped Classical
namespace OMA.aQ
theorem cL {m:ℕ} (D:Set (alternatingGroup (Fin m))) (g:alternatingGroup (Fin m)):
    OMA.bd.residual D g=bD D g.val:=by
  have e:g.val∈Subtype.val '' D↔g∈D:=by
    constructor
    · rintro ⟨a,ha,eq⟩
      exact Subtype.val_injective eq▸ha
    · exact fun h=> ⟨g,h,rfl⟩
  simp only [OMA.bd.residual,OMA.bd.bE,OMA.bd.mass,bD,
    OMA.aR.indicator,e,a1]
theorem gW (a0:dI):
    OMA.b2.H1:=by
  apply g6 a0
  filter_upwards [eventually_ge_atTop 4] with m hm
  intro D
  constructor
  · intro i j
    simpa only [OMA.bd.cell,←cL] using cF hm D i j
  · simpa only [energy,←cL] using eX hm D
end OMA.aQ
end
section
open Module Module.End
open scoped RealInnerProductSpace
namespace OMA.bw
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
theorem gD {T:E→ₗ[ℝ] E} (hT:T.IsPositive) (u:ℝ):
    (Module.finrank ℝ (eigenspace T u):ℝ)*u≤LinearMap.trace ℝ E T:=by
  classical
  let v:=hT.isSymmetric.eigenvalues (n:=Module.finrank ℝ E) rfl
  let s:=Finset.univ.filter fun i=>v i=u
  have hc:s.card=Module.finrank ℝ (eigenspace T u):=
    hT.isSymmetric.card_filter_eigenvalues_eq rfl u
  have ht:LinearMap.trace ℝ E T=∑i,v i:=by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using
      hT.isSymmetric.trace_eq_sum_eigenvalues (n:=Module.finrank ℝ E) rfl
  rw [←hc,ht]
  calc
    (s.card:ℝ)*u=∑_i∈s,u:=by simp
    _=∑i∈s,v i:=Finset.sum_congr rfl fun i hi=> (Finset.mem_filter.mp hi).2.symm
    _≤∑i,v i:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _=>hT.nonneg_eigenvalues rfl i)
theorem i7 {T:E→ₗ[ℝ] E} (hT:T.IsPositive) (d:ℕ)
    (a0:∀u:ℝ,0<u→HasEigenvalue T u→d≤Module.finrank ℝ (eigenspace T u))
    (x:E): (d:ℝ)*⟪x,T x⟫≤LinearMap.trace ℝ E T* ‖x‖^2:=by
  classical
  let v:=hT.isSymmetric.eigenvalues (n:=Module.finrank ℝ E) rfl
  let b:=hT.isSymmetric.eigenvectorBasis (n:=Module.finrank ℝ E) rfl
  have aa (i): (d:ℝ)*v i≤LinearMap.trace ℝ E T:=by
    have bound:=gD hT (v i)
    rcases (hT.nonneg_eigenvalues (n:=Module.finrank ℝ E) rfl i).eq_or_lt with h|h
    · change 0=v i at h
      simpa [←h] using bound
    · have hf:=a0 (v i) h (hT.isSymmetric.hasEigenvalue_eigenvalues rfl i)
      have hf': (d:ℝ)≤Module.finrank ℝ (eigenspace T (v i)):=by exact_mod_cast hf
      exact (mul_le_mul_of_nonneg_right hf' h.le).trans bound
  have action (i):⟪b i,T x⟫=v i*⟪b i,x⟫:=by
    rw [←hT.isSymmetric (b i) x]
    change ⟪T (hT.isSymmetric.eigenvectorBasis rfl i),x⟫=_
    rw [hT.isSymmetric.apply_eigenvectorBasis]
    exact real_inner_smul_left _ _ _
  rw [←b.sum_inner_mul_inner x (T x),←b.sum_sq_inner_right x,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [action,real_inner_comm (b i) x]
  calc
    _=((d:ℝ)*v i)*⟪b i,x⟫^2:=by ring
    _≤_:=mul_le_mul_of_nonneg_right (aa i) (sq_nonneg _)
theorem eT (L:E→ₗ[ℝ] F) (d:ℕ)
    (a0:∀u:ℝ,0<u→HasEigenvalue (L.adjoint.comp L) u→
      d≤Module.finrank ℝ (eigenspace (L.adjoint.comp L) u)) (x:E):
    (d:ℝ)* ‖L x‖^2≤LinearMap.trace ℝ E (L.adjoint.comp L)* ‖x‖^2:=by
  have h:=i7 (LinearMap.isPositive_adjoint_comp_self L) d a0 x
  simpa only [LinearMap.comp_apply,LinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq] using h
theorem dZ {ι:Type*} [Fintype ι] (L:E→ₗ[ℝ] F)
    (b:OrthonormalBasis ι ℝ E):
    LinearMap.trace ℝ E (L.adjoint.comp L)=∑i, ‖L (b i)‖^2:=by
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]
theorem kJ (L:E→ₗ[ℝ] F) (d:ℕ) (hd:0<d)
    (aa:∀u:ℝ,0<u→HasEigenvalue (L.adjoint.comp L) u→
      d≤Module.finrank ℝ (eigenspace (L.adjoint.comp L) u)):
    ‖L.toContinuousLinearMap‖ ≤Real.sqrt (LinearMap.trace ℝ E (L.adjoint.comp L)/d):=by
  have a0: (0:ℝ)<d:=by exact_mod_cast hd
  have ab:0≤LinearMap.trace ℝ E (L.adjoint.comp L):=by
    rw [dZ L (stdOrthonormalBasis ℝ E)]
    exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  change ‖L x‖ ≤_
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (div_nonneg ab a0.le),div_mul_eq_mul_div,le_div_iff₀ a0]
  simpa only [mul_comm (d:ℝ) _] using eT L d aa x
end OMA.bw
end
section
open Module Module.End
namespace OMA.bw
variable {E F ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
theorem fX (L:E→ₗ[ℝ] F) (d:ℕ)
    (ρ:ι→E→ₗ[ℝ] E) (U:Submodule ℝ E)
    (a0:LinearMap.range (L.adjoint.comp L)≤U)
    (aa:∀i x,(L.adjoint.comp L) (ρ i x)=ρ i ((L.adjoint.comp L) x))
    (an:∀W:Submodule ℝ E,W≠ ⊥ →W≤U→
      (∀i x,x∈W→ρ i x∈W)→d≤Module.finrank ℝ W)
    (x:E): (d:ℝ)*‖L x‖^2≤LinearMap.trace ℝ E (L.adjoint.comp L)*‖x‖^2:=by
  apply eT L d _ x
  intro μ ar ab
  apply an _ (hasEigenvalue_iff.mp ab)
  · intro y hy
    have eq:=mem_eigenspace_iff.mp hy
    have af:=U.smul_mem μ⁻¹ (a0 (show (L.adjoint.comp L) y∈
      LinearMap.range (L.adjoint.comp L) from ⟨y,rfl⟩))
    simpa only [eq,smul_smul,inv_mul_cancel₀ ar.ne',one_smul] using af
  · intro i y hy
    rw [mem_eigenspace_iff,aa,mem_eigenspace_iff.mp hy,map_smul]
end OMA.bw
end
section
open Finset Matrix WithLp
open scoped RealInnerProductSpace
namespace OMA.aq
variable {G X:Type*} [Group G] [Fintype G] [DecidableEq G]
noncomputable def aB (f:G→ℝ):=(kernel f).toEuclideanLin
noncomputable def cM (t:G):EuclideanSpace ℝ G→ₗ[ℝ] EuclideanSpace ℝ G where
  toFun v:=toLp 2 (rightTranslate t (ofLp v))
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem gram_apply (f:G→ℝ) (v:EuclideanSpace ℝ G):
    ofLp (((aB f).adjoint.comp (aB f)) v)=
    ((kernel f)ᵀ*kernel f).mulVec (ofLp v):=by
  simp only [aB,LinearMap.comp_apply,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.toEuclideanLin_apply,ofLp_toLp,Matrix.mulVec_mulVec,Matrix.conjTranspose_eq_transpose_of_trivial]
theorem gj (f:G→ℝ) (t:G) (v:EuclideanSpace ℝ G):
    ((aB f).adjoint.comp (aB f)) (cM t v)=
      cM t (((aB f).adjoint.comp (aB f)) v):=by
  apply (WithLp.ofLp_injective 2)
  rw [gram_apply]
  change ((kernel f)ᵀ*kernel f).mulVec (rightTranslate t (ofLp v))=rightTranslate t _
  exact (iA f (ofLp v) t).trans (congrArg (rightTranslate t) (gram_apply f v).symm)
theorem iP (f:G→ℝ):
    LinearMap.trace ℝ _ ((aB f).adjoint.comp (aB f))=(Fintype.card G:ℝ)*energy f:=by
  rw [OMA.bw.dZ (aB f) (EuclideanSpace.basisFun G ℝ),
    ←jI,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp [aB,EuclideanSpace.basisFun_apply,Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct,
    EuclideanSpace.single_apply]
theorem jZ (f a b:G→ℝ):
    ⟪toLp 2 a,(aB f) (toLp 2 (fun y=>b y⁻¹))⟫=
      ∑x,∑y,a x*b y*f (x*y):=by
  rw [aB,Matrix.toEuclideanLin_apply_piLp_toLp,EuclideanSpace.inner_toLp_toLp]
  change (∑x,((kernel f).mulVec (fun y=>b y⁻¹)) x*star (a x))=_
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.mulVec,dotProduct,star_trivial,Finset.sum_mul]
  calc
    _=∑y:G,a x*b y⁻¹*f (x*y⁻¹):=Finset.sum_congr rfl (fun y _=>by simp [kernel];ring)
    _=_:=Equiv.sum_comp (Equiv.inv G) (fun y=>a x*b y*f (x*y))
end OMA.aq
end
section
open Module
namespace OMA.bw
variable {E P ι:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup P] [Module ℝ P]
theorem gJ (e:E≃ₗ[ℝ] P) (ρ:ι→E→ₗ[ℝ] E)
    (σ:ι→P→ₗ[ℝ] P) (U:Submodule ℝ E) (V:Submodule ℝ P)
    (hU:∀x∈U,e x∈V) (a0:∀i x,e (ρ i x)=σ i (e x))
    (d:ℕ) (ab:∀W:Submodule ℝ P,W≠ ⊥ →W≤V→
      (∀i x,x∈W→σ i x∈W)→d≤finrank ℝ W):
    ∀W:Submodule ℝ E,W≠ ⊥ →W≤U→
      (∀i x,x∈W→ρ i x∈W)→d≤finrank ℝ W:=by
  intro W hW inc aa
  let W':=W.map e.toLinearMap
  have hn:W'≠ ⊥ :=by
    intro hb
    apply hW
    apply le_bot_iff.mp
    intro x hx
    have mem:e x∈W':=⟨x,hx,rfl⟩
    rw [hb,Submodule.mem_bot] at mem
    exact (Submodule.mem_bot ℝ).mpr (e.map_eq_zero_iff.mp mem)
  have af:W'≤V:=by rintro _ ⟨x,hx,rfl⟩;exact hU x (inc hx)
  have hs:∀i x,x∈W'→σ i x∈W':=by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨ρ i x,aa i x hx,a0 i x⟩
  exact (ab W' hn af hs).trans_eq (e.finrank_map_eq W)
end OMA.bw
end
section
open Finset Matrix WithLp Module
open scoped RealInnerProductSpace
namespace OMA.aq
variable {G X:Type*} [Group G] [Fintype G] [DecidableEq G] [MulAction G X] [DecidableEq X]
def jC (t:G): (G→ℝ)→ₗ[ℝ] (G→ℝ) where
  toFun:=rightTranslate t
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def br (G X:Type*) [Group G] [Fintype G] [MulAction G X] [DecidableEq X]:Submodule ℝ (G→ℝ) where
  carrier:={f | ∀i j:X,∑g,coordinate i j g*f g=0}
  zero_mem':=by simp
  add_mem':=by intro f h hf hh i j;simp only [Pi.add_apply,mul_add,sum_add_distrib,hf i j,hh i j,add_zero]
  smul_mem':=by
    intro c f hf i j
    change (∑g,coordinate i j g* (c*f g))=0
    simpa only [mul_left_comm (coordinate i j _) c,←Finset.mul_sum,hf i j,mul_zero]
theorem ck (f:G→ℝ):f∈br G X↔
    ∀i j:X,(∑g,if g•i=j then f g else 0)=0:=by
  change (∀i j:X,∑g,coordinate i j g*f g=0)↔_
  simp only [coordinate,ite_mul,one_mul,zero_mul]
def dm (G X:Type*) [Group G] [Fintype G] [MulAction G X] [DecidableEq X] (d:ℕ):Prop:=
  ∀W:Submodule ℝ (G→ℝ),W≠ ⊥ →W≤br G X→
    (∀t x,x∈W→ rightTranslate t x∈W)→d≤finrank ℝ W
theorem gH (f:G→ℝ) (hf:f∈br G X):
    LinearMap.range ((aB f).adjoint.comp (aB f))≤
      (br G X).comap (WithLp.linearEquiv 2 ℝ (G→ℝ)).toLinearMap:=by
  rintro _ ⟨x,rfl⟩ i j
  have hz:aB f (toLp 2 (coordinate i j))=0:=by
    apply (WithLp.ofLp_injective 2)
    funext t
    exact (eM f i j t).trans ((ck f).mp hf j (t•i))
  have h:=LinearMap.adjoint_inner_left (aB f) (toLp 2 (coordinate i j)) ((aB f) x)
  rw [hz,inner_zero_right] at h
  change (∑g,coordinate i j g* (ofLp ((aB f).adjoint ((aB f) x))) g)=0
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,ofLp_toLp] using h
theorem dX {d:ℕ} (a0:dm G X d) (f:G→ℝ)
    (hf:f∈br G X) (a b:G→ℝ):
    (∑x,∑y,a x*b y*f (x*y))^2*d≤ (Fintype.card G:ℝ)*energy f*energy a*energy b:=by
  let e:=WithLp.linearEquiv 2 ℝ (G→ℝ)
  let U:=(br G X).comap e.toLinearMap
  have gt:=OMA.bw.gJ e cM jC U
    (br G X) (fun _ h=>h) (fun _ _=>rfl) d a0
  let v:=toLp 2 (fun y=>b y⁻¹)
  let u:=toLp 2 a
  have bound:=OMA.bw.fX (aB f) d cM U
    (gH f hf) (gj f) gt v
  rw [iP] at bound
  have hu: ‖u‖^2=energy a:=EuclideanSpace.real_norm_sq_eq _
  have hv: ‖v‖^2=energy b:=by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp (Equiv.inv G) (fun y=>b y^2)
  rw [hv] at bound
  have cauchy:=pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u ((aB f) v)) 2
  rw [sq_abs,mul_pow,hu] at cauchy
  have ce:=mul_le_mul_of_nonneg_right cauchy (Nat.cast_nonneg d)
  have be:=mul_le_mul_of_nonneg_left bound (show 0≤energy a from Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  rw [←jZ]
  change ⟪u,(aB f) v⟫^2*d≤_
  linarith only [ce,be]
end OMA.aq
end
section
open Filter Finset OMA.aq
open scoped Classical
namespace OMA.aQ
def d2:Prop:=∃L:ℝ,0≤L∧∀ᶠ m:ℕ in atTop,
  ∃d:ℕ,(m:ℝ)^2≤L^2* (d:ℝ)∧dm (alternatingGroup (Fin m)) (Fin m) d
theorem gp (h:d2):dI:=by
  rcases h with ⟨L,hL,hg⟩
  refine ⟨L,hL,?_⟩
  filter_upwards [hg] with m hg
  obtain ⟨d,scale,dim⟩:=hg
  refine ⟨d,scale,?_⟩
  intro f null A B
  have hf:f∈br (alternatingGroup (Fin m)) (Fin m):=(ck f).mpr null
  have bound:=dX dim f hf (fun a=>if a∈A then 1 else 0)
    (fun b=>if b∈B then 1 else 0)
  rw [cd A,cd B,du] at bound
  rw [eY A B f]
  exact bound
theorem fA (h:d2):
    OMA.b2.H1:=
  gW (gp h)
end OMA.aQ
end
section
open Filter Finset
namespace OMA.aq
theorem gL:OMA.aQ.d2:=by
  refine ⟨8,by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with m hm
  let d:=m^2/32
  refine ⟨d, ?_, ?_⟩
  · have hs:32≤ m^2:=by nlinarith [Nat.mul_le_mul hm hm]
    have a0:m^2≤64*d:=by dsimp [d];omega
    norm_num
    exact_mod_cast a0
  · intro W hW inside aa
    have bound:=dR (by omega :10≤ m) W hW aa
      (fun f hf=> (ck f).mp (inside hf))
    dsimp [d]
    omega
theorem complete:OMA.b2.H1:=
  OMA.aQ.fA gL
end OMA.aq
end
theorem OMA.Green4Mixing.jH:OMA.b2.H1:=OMA.aq.complete
end
section
section
section
open Filter
namespace OMA.b4
theorem cJ {m a:ℝ} (hm:0< m) (ha:1/m≤a) (aa:a≤1):
    0≤Real.log (1/a)∧Real.log (1/a)≤Real.log m:=by
  have a0:0<a:=(by positivity :0<1/m).trans_le ha
  refine ⟨Real.log_nonneg ((le_div_iff₀ a0).mpr (by simpa using aa)), ?_⟩
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ a0]
  simpa [mul_comm] using (div_le_iff₀ hm).mp ha
theorem de {m D L a q:ℝ} (k:ℕ) (hm:1≤ m) (hD:0<D)
    (hL:0≤L) (ha:1/m≤a) (aP:a≤1) (hq:0≤q)
    (af: (D*L)^2*Real.log m^(2*k)/m≤q):
    a*L*Real.log (1/a)^k*Real.sqrt (q/m)≤a*q/D:=by
  have a0:0< m:=by linarith
  have ar:0≤a:=le_trans (by positivity:0≤1/m) ha
  have ab:=cJ a0 ha aP
  have hpow:=pow_le_pow_left₀ ab.1 ab.2 k
  have aa:0≤q/m:=by positivity
  have an: (D*L*Real.log m^k)^2≤q*m:=by
    rw [mul_pow,←pow_mul,Nat.mul_comm k 2]
    exact (div_le_iff₀ a0).mp af
  have aN:D*L*Real.log m^k*Real.sqrt (q/m)≤q:=by
    apply le_of_pow_le_pow_left₀ (by decide :2≠0) hq
    calc
      _=(D*L*Real.log m^k)^2* (q/m):=by rw [mul_pow,Real.sq_sqrt aa]
      _≤ (q*m)* (q/m):=mul_le_mul_of_nonneg_right an aa
      _=_:=by field_simp
  have hs:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hD.le hL)) (Real.sqrt_nonneg (q/m))
  have h:=mul_le_mul_of_nonneg_left (hs.trans aN) ar
  rw [le_div_iff₀ hD]
  linarith only [h]
theorem g0 (D L:ℝ) (k:ℕ) (hD:0<D) (hL:0≤L):
    ∀ᶠ m:ℕ in atTop,∀a b c:ℝ,
      1/(m:ℝ)≤a→a≤1→1/(m:ℝ)≤b→b≤1→1/(m:ℝ)≤c→c≤1→
      L*(a*b*c)*Real.log (1/(a*b*c))^k/Real.sqrt m≤ (a*b*c)/D:=by
  have aS:=OMA.al.c8 (D*L*3^k) k
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [aS,eventually_ge_atTop (1:ℕ)] with m an hm a b c ha ba hb bc hc hc'
  have a0: (0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
  have aa:=lt_of_lt_of_le (by positivity :0<1/(m:ℝ)) ha
  have ab:=lt_of_lt_of_le (by positivity :0<1/(m:ℝ)) hb
  have aW:=lt_of_lt_of_le (by positivity :0<1/(m:ℝ)) hc
  have ar:=cJ a0 ha ba
  have aN:=cJ a0 hb bc
  have aP:=cJ a0 hc hc'
  have af:Real.log (1/(a*b*c))=Real.log (1/a)+Real.log (1/b)+Real.log (1/c):=by
    simp only [one_div,Real.log_inv,Real.log_mul (mul_ne_zero aa.ne' ab.ne') aW.ne',
      Real.log_mul aa.ne' ab.ne'];ring
  have bS:0≤Real.log (1/(a*b*c)):=by rw [af];linarith only [ar.1,aN.1,aP.1]
  have bP:Real.log (1/(a*b*c))≤3*Real.log m:=by rw [af];linarith only [ar.2,aN.2,aP.2]
  have hpow:=pow_le_pow_left₀ bS bP k
  rw [mul_pow] at hpow
  rw [Real.rpow_zero,mul_one,←Real.sqrt_eq_rpow] at an
  have hbound:D*L*Real.log (1/(a*b*c))^k≤Real.sqrt m:=by
    linarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hL),an]
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 a0) hD]
  linarith only [mul_le_mul_of_nonneg_right hbound (by positivity :0≤a*b*c)]
end OMA.b4
end
section
open Filter
namespace OMA.b4
noncomputable def cp (m L:ℝ) (k j:ℕ) (a b c:ℝ):ℝ:=
  a*L*Real.log (1/a)^k*Real.sqrt (b*c/m)+
  b*L*Real.log (1/b)^k*Real.sqrt (c*a/m)+
  c*L*Real.log (1/c)^k*Real.sqrt (a*b/m)+
  L*(a*b*c)*Real.log (1/(a*b*c))^j/Real.sqrt m
theorem fJ (L:ℝ) (k j:ℕ) (hL:0≤L):
    ∀ᶠ m:ℕ in atTop,∀a b c:ℝ,0≤a→a≤1→0≤b→b≤1→0≤c→c≤1→
      max 1 ((16*L)^2)*Real.log (m:ℝ)^(2*k)/m≤ min (a*b) (min (b*c) (c*a))→
      cp m L k j a b c≤ (a*b*c)/4:=by
  filter_upwards [g0 16 L j (by norm_num) hL,
    el ((16*L)^2) (2*k),cX,eventually_ge_atTop (1:ℕ)]
    with m aW aa bc hm a b c ha af hb an hc hc' a0
  have ar: (1:ℝ)≤ m:=by exact_mod_cast hm
  have ab: (16*L)^2*Real.log (m:ℝ)^(2*k)/m≤
       max 1 ((16*L)^2)*Real.log (m:ℝ)^(2*k)/m:=by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) _)
  rw [le_min_iff,le_min_iff] at a0
  have aN:1/(m:ℝ)≤a:=(aa.trans a0.1).trans (by simpa using mul_le_mul_of_nonneg_left an ha)
  have aP:1/(m:ℝ)≤b:=(aa.trans a0.2.1).trans (by simpa using mul_le_mul_of_nonneg_left hc' hb)
  have aS:1/(m:ℝ)≤c:=(aa.trans a0.2.2).trans (by simpa using mul_le_mul_of_nonneg_left af hc)
  have h₁:=de k ar (by norm_num : (0:ℝ)<16) hL aN af
    (mul_nonneg hb hc) (ab.trans a0.2.1)
  have h₂:=de k ar (by norm_num : (0:ℝ)<16) hL aP an
    (mul_nonneg hc ha) (ab.trans a0.2.2)
  have h₃:=de k ar (by norm_num : (0:ℝ)<16) hL aS hc'
    (mul_nonneg ha hb) (ab.trans a0.1)
  have ba:=aW a b c aN af aP an aS hc'
  unfold cp
  linarith only [h₁,h₂,h₃,ba]
end OMA.b4
end
section
open Filter OMA.ax
namespace OMA.b4
theorem bZ {m:ℕ} (A:Set (alternatingGroup (Fin m))):a1 A≤1:=by
  have h:=Nat.card_le_card_of_injective (fun g:alternatingGroup (Fin m)=> (g:Equiv.Perm (Fin m)))
    Subtype.val_injective
  rw [Nat.card_perm,Nat.card_fin] at h
  unfold a1
  apply (div_le_one (show 0< (m.factorial:ℝ) by positivity)).mpr
  exact_mod_cast A.ncard_le_card.trans h
def eH:Prop:=∃L:ℝ,0≤L∧∃k j:ℕ,∀ᶠ m:ℕ in atTop,
  ∀A B D:Set (alternatingGroup (Fin m)),
    0<a1 A→0<a1 B→0<a1 D→
    -cp m L k j (a1 A) (a1 B) (a1 D)≤aU A B D
theorem fM (H:eH):
    OMA.b2.H2:=by
  obtain ⟨L,hL,k,j,hb⟩:=H
  refine ⟨max 1 ((16*L)^2),by positivity,2*k, ?_⟩
  filter_upwards [hb,fJ L k j hL,
    el ((16*L)^2) (2*k),eventually_ge_atTop (1:ℕ)] with m aP aN ar hm
  intro A B D
  change max 1 ((16*L)^2)*Real.log (m:ℝ)^(2*k)/m< min (a1 A*a1 B)
    (min (a1 B*a1 D) (a1 D*a1 A))→
    -(a1 A*a1 B*a1 D)/4≤aU A B D
  intro aa
  have ha:0≤a1 A:=by unfold a1;positivity
  have ab:0≤a1 B:=by unfold a1;positivity
  have hd:0≤a1 D:=by unfold a1;positivity
  have hn: (0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
  have aS:=lt_of_lt_of_le (by positivity : (0:ℝ)<1/m) ar
  have a0:=aS.trans aa
  simp only [lt_min_iff] at a0
  have aW:0<a1 A:=by
    rcases ha.eq_or_lt with he | he
    · simp [←he] at a0
    · exact he
  have ba:0<a1 B:=by
    rcases ab.eq_or_lt with he | he
    · simp [←he] at a0
    · exact he
  have bc:0<a1 D:=by
    rcases hd.eq_or_lt with he | he
    · simp [←he] at a0
    · exact he
  have af:=aN _ _ _ ha (bZ _) ab (bZ _) hd (bZ _) aa.le
  have an:=aP A B D aW ba bc
  linarith only [af,an]
end OMA.b4
end
end
section
open scoped BigOperators Matrix.Norms.Frobenius
namespace OMA.bH
variable {I J K:Type*} [Fintype I] [Fintype J] [Fintype K]
theorem bK (X:Matrix I J ℝ):
    ‖X‖ =Real.sqrt (∑i,∑j,(X i j)^2):=by
  rw [Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]
theorem fk (X Y:Matrix I J ℝ):
    ∑i,∑j,X i j*Y i j≤ ‖X‖ * ‖Y‖ :=by
  rw [bK,bK]
  simpa only [Fintype.sum_prod_type] using
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p:I×J↦X p.1 p.2) (fun p↦Y p.1 p.2))
theorem jw (X Y:Matrix I J ℝ):
    |∑i,∑j,X i j*Y i j| ≤ ‖X‖ * ‖Y‖ :=by
  apply abs_le.mpr
  constructor
  · have h:=fk X (-Y)
    simp only [Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib,norm_neg] at h
    linarith
  · exact fk X Y
noncomputable def contraction (B:Matrix I K ℝ) (A:Matrix K J ℝ) (D:Matrix I J ℝ):ℝ:=
  ∑i,∑j,∑k,B i k*A k j*D i j
theorem b8 (B:Matrix I K ℝ) (A:Matrix K J ℝ) (D:Matrix I J ℝ):
    |contraction B A D| ≤ ‖B‖ * ‖A‖ * ‖D‖ :=by
  calc
    |contraction B A D| =|∑i,∑j,(B*A) i j*D i j| :=by
      simp only [contraction,Matrix.mul_apply,Finset.sum_mul]
    _≤ ‖B*A‖ * ‖D‖ :=jw _ _
    _≤_:=mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul B A) (norm_nonneg D)
theorem bx (B:Matrix I K ℝ) (A:Matrix K J ℝ) (D:Matrix I J ℝ)
    (hB:∀i k,0≤B i k) (hA:∀k j,0≤A k j) (hD:∀i j,0≤D i j):
    0≤contraction B A D:=by
  exact Finset.sum_nonneg fun i _↦Finset.sum_nonneg fun j _↦Finset.sum_nonneg fun k _↦
    mul_nonneg (mul_nonneg (hB i k) (hA k j)) (hD i j)
theorem d7 (B C:Matrix I K ℝ) (A:Matrix K J ℝ) (D:Matrix I J ℝ):
    contraction (B-C) A D=contraction B A D-contraction C A D:=by
  simp only [contraction,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
theorem cZ (B:Matrix I K ℝ) (A C:Matrix K J ℝ) (D:Matrix I J ℝ):
    contraction B (A-C) D=contraction B A D-contraction B C D:=by
  simp only [contraction,Matrix.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
theorem d3 (B:Matrix I K ℝ) (A:Matrix K J ℝ) (D C:Matrix I J ℝ):
    contraction B A (D-C)=contraction B A D-contraction B A C:=by
  simp only [contraction,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]
theorem i3 (Bp Bn:Matrix I K ℝ) (Ap An:Matrix K J ℝ)
    (Dp Dn:Matrix I J ℝ) (af:∀i k,0≤Bp i k) (ab:∀i k,0≤Bn i k)
    (aa:∀k j,0≤Ap k j) (a0:∀k j,0≤An k j)
    (ar:∀i j,0≤Dp i j) (an:∀i j,0≤Dn i j):
    -(‖Bn‖ * ‖Ap‖ * ‖Dp‖ + ‖Bp‖ * ‖An‖ * ‖Dp‖ + ‖Bp‖ * ‖Ap‖ * ‖Dn‖ +
      ‖Bn‖ * ‖An‖ * ‖Dn‖)≤contraction (Bp-Bn) (Ap-An) (Dp-Dn):=by
  rw [d7]
  simp only [cZ,d3]
  linarith only [bx Bp Ap Dp af aa ar,
    bx Bn An Dp ab a0 ar,bx Bn Ap Dn ab aa an,
    bx Bp An Dn af a0 an,
    (abs_le.mp (b8 Bn Ap Dp)).2,(abs_le.mp (b8 Bp An Dp)).2,
    (abs_le.mp (b8 Bp Ap Dn)).2,(abs_le.mp (b8 Bn An Dn)).2]
noncomputable def aC (X:Matrix I J ℝ):Matrix I J ℝ:=X.map (fun x↦max x 0)
noncomputable def a7 (X:Matrix I J ℝ):Matrix I J ℝ:=X.map (fun x↦max (-x) 0)
theorem cA (X:Matrix I J ℝ):aC X-a7 X=X:=by
  ext i j
  change max (X i j) 0-max (-(X i j)) 0=X i j
  by_cases h:0≤X i j
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · have h':=le_of_not_ge h
    simp [max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
theorem eo (X:Matrix I J ℝ): ‖aC X‖ ≤ ‖X‖ :=by
  rw [bK,bK]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (max (X i j) 0)^2≤ (X i j)^2
  by_cases h:0≤X i j
  · simp [max_eq_left h]
  · simp [max_eq_right (le_of_not_ge h),sq_nonneg]
theorem iO (B:Matrix I K ℝ) (A:Matrix K J ℝ) (D:Matrix I J ℝ):
    -(‖a7 B‖ * ‖A‖ * ‖D‖ + ‖B‖ * ‖a7 A‖ * ‖D‖ +
      ‖B‖ * ‖A‖ * ‖a7 D‖ + ‖a7 B‖ * ‖a7 A‖ * ‖a7 D‖)
      ≤contraction B A D:=by
  have h:=i3 (aC B) (a7 B) (aC A)
    (a7 A) (aC D) (a7 D) (fun _ _↦le_max_right _ _)
    (fun _ _↦le_max_right _ _) (fun _ _↦le_max_right _ _) (fun _ _↦le_max_right _ _)
    (fun _ _↦le_max_right _ _) (fun _ _↦le_max_right _ _)
  rw [cA,cA,cA] at h
  apply le_trans _ h
  apply neg_le_neg
  gcongr <;>apply eo
end OMA.bH
end
section
namespace OMA.b4
private theorem j5 {m:ℝ} (hm:2≤ m):
    (Real.sqrt m)^3/(m-1)^2≤4/Real.sqrt m:=by
  have a0:0< m:=by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith :0< m-1)) (Real.sqrt_pos.mpr a0)]
  have aa:=Real.sq_sqrt a0.le
  calc
    (Real.sqrt m)^3*Real.sqrt m=((Real.sqrt m)^2)^2:=by ring
    _=m^2:=by rw [aa]
    _≤_:=by nlinarith only [mul_nonneg (show 0≤ m-2 by linarith) (show 0≤3*m-2 by linarith)]
private theorem fe {m u v w A B C:ℝ} (hm:2≤ m)
    (hu:0≤u) (hv:0≤v) (hw:0≤w) (hA:0≤A) (hB:0≤B) (hC:0≤C)
    (a0:u≤Real.sqrt m*A) (aa:v≤Real.sqrt m*B) (ab:w≤Real.sqrt m*C):
    u*v*w/(m-1)^2≤4/Real.sqrt m*(A*B*C):=calc
  _≤ (Real.sqrt m*A)*(Real.sqrt m*B)*(Real.sqrt m*C)/(m-1)^2:=by
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul a0 aa hv (by positivity))
      ab hw (by positivity)) (sq_nonneg _)
  _=(Real.sqrt m)^3/(m-1)^2*(A*B*C):=by ring
  _≤_:=mul_le_mul_of_nonneg_right (j5 hm) (by positivity)
private theorem dr {m L a b c vA uB uC:ℝ} (k:ℕ) (hm:2≤ m)
    (hL:1≤L) (ha:0<a) (ar:a≤1) (hb:0<b) (hc:0<c)
    (aS:0≤vA) (aN:0≤uB) (aP:0≤uC)
    (af:vA≤Real.sqrt m*a*L*Real.log (1/a)^k)
    (a0:uB≤Real.sqrt (m*b)) (aa:uC≤Real.sqrt (m*c)):
    vA*uB*uC/(m-1)^2≤a*(4*L^3)*Real.log (1/a)^k*Real.sqrt (b*c/m):=by
  have an:0≤ m:=by linarith
  have aW:0≤L:=by linarith
  have hl:=Real.log_nonneg (show 1≤1/a from (le_div_iff₀ ha).mpr (by simpa using ar))
  rw [Real.sqrt_mul an] at a0 aa
  have ab:vA≤Real.sqrt m*(a*L*Real.log (1/a)^k):=by linarith only [af]
  have h:=fe hm aS aN aP (by positivity) (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)
    ab a0 aa
  calc
    _≤_:=h
    _=a*(4*L)*Real.log (1/a)^k*Real.sqrt (b*c/m):=by
      rw [Real.sqrt_div (mul_nonneg hb.le hc.le),Real.sqrt_mul hb.le];ring
    _≤_:=by
      have hpow:=le_self_pow₀ hL (by decide :3≠0)
      have factor:0≤4*a*Real.log (1/a)^k*Real.sqrt (b*c/m):=by positivity
      linarith only [mul_le_mul_of_nonneg_right hpow factor]
private theorem ki {a b c:ℝ} (k:ℕ) (ha:0<a) (ar:a≤1)
    (hb:0<b) (aN:b≤1) (hc:0<c) (hc':c≤1):
    Real.log (1/a)^k*Real.log (1/b)^k*Real.log (1/c)^k≤Real.log (1/(a*b*c))^(3*k):=by
  have nonneg {x:ℝ} (hx:0<x) (aP:x≤1):0≤Real.log (1/x):=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using aP))
  have aa:=nonneg ha ar
  have ab:=nonneg hb aN
  have af:=nonneg hc hc'
  have an:Real.log (1/(a*b*c))=Real.log (1/a)+Real.log (1/b)+Real.log (1/c):=by
    simp only [one_div,Real.log_inv,Real.log_mul (mul_ne_zero ha.ne' hb.ne') hc.ne',
      Real.log_mul ha.ne' hb.ne'];ring
  let a0:=Real.log (1/(a*b*c))
  have aS:0≤a0:=by dsimp [a0];linarith only [an,aa,ab,af]
  have hpow {x:ℝ} (h:0≤x) (h':x≤a0):x^k≤a0^k:=pow_le_pow_left₀ h h' k
  have A:=hpow aa (by dsimp [a0];linarith only [an,ab,af])
  have B:=hpow ab (by dsimp [a0];linarith only [an,aa,af])
  have C:=hpow af (by dsimp [a0];linarith only [an,aa,ab])
  calc
    _≤a0^k*a0^k*a0^k:=
      mul_le_mul (mul_le_mul A B (by positivity) (by positivity)) C (by positivity) (by positivity)
    _=_:=by change _=a0^(3*k);rw [show 3*k=k+k+k by omega,pow_add,pow_add]
theorem g1 {m L a b c uA uB uC vA vB vC:ℝ} (k:ℕ)
    (hm:2≤ m) (hL:1≤L) (ha:0<a) (aa:a≤1) (hb:0<b) (ab:b≤1)
    (hc:0<c) (hc':c≤1) (af:0≤uA) (an:0≤uB) (ar:0≤uC)
    (aN:0≤vA) (aP:0≤vB) (aS:0≤vC)
    (aW:uA≤Real.sqrt (m*a)) (ba:uB≤Real.sqrt (m*b)) (bc:uC≤Real.sqrt (m*c))
    (bP:vA≤Real.sqrt m*a*L*Real.log (1/a)^k)
    (bS:vB≤Real.sqrt m*b*L*Real.log (1/b)^k)
    (bW:vC≤Real.sqrt m*c*L*Real.log (1/c)^k):
    (vB*uA*uC+uB*vA*uC+uB*uA*vC+vB*vA*vC)/(m-1)^2≤
      cp m (4*L^3) k (3*k) a b c:=by
  have sA:=dr k hm hL ha aa hb hc aN an ar bP ba bc
  have sB:=dr k hm hL hb ab hc ha aP ar af bS bc aW
  have sC:=dr k hm hL hc hc' ha hb aS af an bW aW ba
  have da:0≤L:=by linarith
  have a0 {x:ℝ} (hx:0<x) (cr:x≤1):0≤Real.log (1/x):=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using cr))
  have ct:=a0 ha aa
  have d1:=a0 hb ab
  have d6:=a0 hc hc'
  have den:=fe hm aP aN aS
    (by positivity :0≤b*L*Real.log (1/b)^k)
    (by positivity :0≤a*L*Real.log (1/a)^k)
    (by positivity :0≤c*L*Real.log (1/c)^k)
    (by linarith only [bS]) (by linarith only [bP]) (by linarith only [bW])
  have fac:0≤4*L^3*(a*b*c)/Real.sqrt m:=by positivity
  have ca:=mul_le_mul_of_nonneg_left (ki k ha aa hb ab hc hc') fac
  have cf:vB*vA*vC/(m-1)^2≤4*L^3*(a*b*c)*Real.log (1/(a*b*c))^(3*k)/Real.sqrt m:=by
    calc
      _≤_:=den
      _=(4*L^3*(a*b*c)/Real.sqrt m)*
          (Real.log (1/a)^k*Real.log (1/b)^k*Real.log (1/c)^k):=by ring
      _≤_:=ca
      _=_:=by ring
  unfold cp
  simp only [add_div]
  have eA:vA*uB*uC/(m-1)^2=uB*vA*uC/(m-1)^2:=by ring
  have eB:vB*uC*uA/(m-1)^2=vB*uA*uC/(m-1)^2:=by ring
  have eC:vC*uA*uB/(m-1)^2=uB*uA*vC/(m-1)^2:=by ring
  rw [eA] at sA
  rw [eB] at sB
  rw [eC] at sC
  linarith only [sA,sB,sC,cf]
end OMA.b4
end
section
open Filter OMA.ax OMA.b4 OMA.bH
open scoped Matrix.Norms.Frobenius
namespace OMA.bm
noncomputable def ao {m:ℕ} (A:Set (alternatingGroup (Fin m))):
    Matrix (Fin m) (Fin m) ℝ:=ah A
def dC:Prop:=∀ᶠ m:ℕ in atTop,∀A:Set (alternatingGroup (Fin m)),
  ‖ao A‖ ≤Real.sqrt ((m:ℝ)*a1 A)
def cG:Prop:=∃L:ℝ,1≤L∧∃k:ℕ,∀ᶠ m:ℕ in atTop,
  ∀A:Set (alternatingGroup (Fin m)),0<a1 A→
    ‖a7 (ao A)‖ ≤Real.sqrt m*a1 A*L*Real.log (1/a1 A)^k
theorem ef {m:ℕ} (A B D:Set (alternatingGroup (Fin m))):
    aU A B D=
      contraction (ao B) (ao A) (ao D)/ ((m:ℝ)-1)^2:=rfl
theorem fY:dC→cG→eH:=by
  rintro aa ⟨L,hL,k,a0⟩
  refine ⟨4*L^3,by positivity,k,3*k, ?_⟩
  filter_upwards [aa,a0,eventually_ge_atTop 2] with m hu hv hm
  intro A B D ha hb hd
  let X:=ao A
  let Y:=ao B
  let Z:=ao D
  have ab: (2:ℝ)≤ m:=by exact_mod_cast hm
  have scalar:=g1 k ab hL ha (bZ _) hb (bZ _)
    hd (bZ _) (norm_nonneg X) (norm_nonneg Y) (norm_nonneg Z)
    (norm_nonneg (a7 X)) (norm_nonneg (a7 Y)) (norm_nonneg (a7 Z))
    (hu A) (hu B) (hu D) (hv A ha) (hv B hb) (hv D hd)
  have transfer:=div_le_div_of_nonneg_right (iO Y X Z)
    (sq_nonneg ((m:ℝ)-1))
  rw [neg_div] at transfer
  rw [ef]
  exact (neg_le_neg scalar).trans transfer
theorem fC (p:dC) (n:cG):
    OMA.b2.H2:=
  fM (fY p n)
end OMA.bm
end
section
section
end
section
end
section
end
section
open Finset
end
section
open Finset
end
section
end
end
section
open Filter OMA.ax OMA.bH
open scoped Matrix.Norms.Frobenius
namespace OMA.bm
theorem jn:dC:=by
  filter_upwards [eventually_ge_atTop 2] with m hm
  intro A
  rw [bK]
  apply Real.sqrt_le_sqrt
  have h:=OMA.aR.dV hm A
  change (∑i:Fin m,∑j:Fin m,(ao A i j)^2)≤ ((m:ℝ)-1)*a1 A at h
  have h0:0≤a1 A:=by unfold a1;positivity
  linarith
theorem fF (H:cG):
    OMA.b2.H2:=
  fC jn H
end OMA.bm
end
section
open Filter OMA.ax OMA.aR
namespace OMA.aw
noncomputable def ag {m:ℕ} (A:Set (alternatingGroup (Fin m))) (i j:Fin m):ℝ:=
  (m:ℝ)* ({g∈A | g.val i=j}.ncard:ℝ)/A.ncard
def d0:Prop:=∀ᶠ m:ℕ in atTop,∀A:Set (alternatingGroup (Fin m)),
  0<a1 A→∑i,∑j,ag A i j*Real.log (ag A i j)≤
    2*(m:ℝ)*Real.log (1/a1 A)
theorem cN {m:ℕ} {A:Set (alternatingGroup (Fin m))} (h:0<a1 A):
    0< (A.ncard:ℝ):=(div_pos_iff_of_pos_right (by positivity :0< (m.factorial:ℝ))).mp h
theorem bz {m:ℕ} (A:Set (alternatingGroup (Fin m))) (i j:Fin m):
    0≤ag A i j:=by unfold ag;positivity
theorem dF {m:ℕ} (A:Set (alternatingGroup (Fin m))) (ha:0<a1 A) (i:Fin m):
    ∑j,ag A i j=m:=by
  have hs:=f4 (indicator A) i
  simp only [aE,cB,bB] at hs
  simp only [ag,←Finset.sum_div,←Finset.mul_sum,hs]
  field_simp [(cN ha).ne']
theorem d5 {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m)))
    (ha:0<a1 A) (i j:Fin m):
    ah A i j=((m:ℝ)-1)/m*a1 A* (ag A i j-1):=by
  have a0:=cN ha
  have ab:0< (m:ℝ):=by exact_mod_cast (show 0< m by omega)
  have aa: (0:ℝ)< (m-1).factorial:=by positivity
  have hf:m.factorial=m* (m-1).factorial:=by cases m<;>simp_all [Nat.factorial_succ]
  simp only [ah,a1,ag,hf,Nat.cast_mul]
  field_simp [a0.ne',ab.ne',aa.ne']<;>ring
theorem ko {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m))):
    a1 A≤ (1:ℝ)/2:=by
  letI:Nontrivial (Fin m):=Fin.nontrivial_iff_two_le.mpr hm
  have card:2*Nat.card (alternatingGroup (Fin m))=m.factorial:=by
    simpa only [Nat.card_perm,Nat.card_fin] using two_mul_nat_card_alternatingGroup (α:=Fin m)
  have hc:2*A.ncard≤ m.factorial:=by rw [←card];exact Nat.mul_le_mul_left _ A.ncard_le_card
  have hr:2* (A.ncard:ℝ)≤ m.factorial:=by exact_mod_cast hc
  unfold a1
  apply (div_le_iff₀ (by positivity)).mpr
  linarith
end OMA.aw
end
section
namespace OMA.aw
theorem e4 {x:ℝ} (hx:0≤x):
    max (1-x) 0^2≤2* (x*Real.log x-x+1):=by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num
  by_cases a0:x≤1
  · have b:=Real.self_le_sinh_iff.mpr (neg_nonneg.mpr (Real.log_nonpos hx.le a0))
    rw [Real.sinh_eq,neg_neg,Real.exp_neg,Real.exp_log hx] at b
    have bound:=mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp b) hx.le
    rw [mul_sub,mul_inv_cancel₀ hx.ne'] at bound
    rw [max_eq_left (by linarith)]
    nlinarith
  · have bound:=mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ hx.ne'] at bound
    rw [max_eq_right (by linarith)]
    nlinarith
theorem eU: (1:ℝ)/2≤Real.log 2:=by
  have h:=Real.one_sub_inv_le_log_of_pos (x:=(2:ℝ)) (by norm_num)
  norm_num at h⊢
  linarith
theorem kH {a:ℝ} (ha:0<a) (ab:a≤1/2):
    Real.sqrt (Real.log (1/a))≤2*Real.log (1/a):=by
  have a0: (2:ℝ)≤1/a:=(le_div_iff₀ ha).mpr (by linarith)
  have aa:=eU.trans (Real.log_le_log (by norm_num) a0)
  have h:=Real.sq_sqrt (show 0≤Real.log (1/a) by linarith)
  nlinarith [Real.sqrt_nonneg (Real.log (1/a)),sq_nonneg (Real.sqrt (Real.log (1/a))-1/2)]
end OMA.aw
end
section
open Filter OMA.ax OMA.bH
open scoped Matrix.Norms.Frobenius
namespace OMA.aw
theorem iU {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m)))
    (ha:0<a1 A) (i j:Fin m):
    (max (-(ah A i j)) 0)^2≤ ((a1 A)^2*2)*
      (ag A i j*Real.log (ag A i j)-ag A i j+1):=by
  set x:=ag A i j
  have hx:0≤x:=bz _ _ _
  have an: (2:ℝ)≤ m:=by exact_mod_cast hm
  have aa:0≤ ((m:ℝ)-1)/m:=div_nonneg (by linarith) (by linarith)
  have ab: ((m:ℝ)-1)/m≤1:=(div_le_one (by linarith)).mpr (by linarith)
  have af:=mul_le_of_le_one_left ha.le ab
  have hs:=mul_nonneg aa ha.le
  have point:max (-(ah A i j)) 0≤a1 A*max (1-x) 0:=by
    rw [d5 hm A ha]
    change max (-(((m:ℝ)-1)/m*a1 A* (x-1))) 0≤_
    rw [show -(((m:ℝ)-1)/m*a1 A* (x-1))=((m:ℝ)-1)/m*a1 A* (1-x) by ring]
    by_cases h:0≤1-x
    · rw [max_eq_left (mul_nonneg hs h),max_eq_left h]
      exact mul_le_mul_of_nonneg_right af h
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_ge h)),
        max_eq_right (le_of_not_ge h),mul_zero]
  have a0:=pow_le_pow_left₀ (le_max_right _ _) point 2
  rw [mul_pow] at a0
  refine a0.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (e4 hx) (sq_nonneg _)
theorem e9 {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m)))
    (ha:0<a1 A)
    (a0:∑i,∑j,ag A i j*Real.log (ag A i j)≤2*(m:ℝ)*Real.log (1/a1 A)):
    ∑i,∑j,(max (-(ah A i j)) 0)^2≤
      4*(m:ℝ)*(a1 A)^2*Real.log (1/a1 A):=by
  have row (i:Fin m):
      (∑j,(ag A i j*Real.log (ag A i j)-ag A i j+1))=
      ∑j,ag A i j*Real.log (ag A i j):=by
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,dF A ha i]
    simp
  calc
    _≤∑i,∑j,((a1 A)^2*2)*
        (ag A i j*Real.log (ag A i j)-ag A i j+1):=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>iU hm A ha i j
    _=((a1 A)^2*2)*∑i,∑j,ag A i j*Real.log (ag A i j):=by
      simp_rw [←Finset.mul_sum,row]
    _≤ ((a1 A)^2*2)* (2*(m:ℝ)*Real.log (1/a1 A)):=
      mul_le_mul_of_nonneg_left a0 (by positivity)
    _=_:=by ring
theorem i4 {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m)))
    (ha:0<a1 A)
    (aa:∑i,∑j,ag A i j*Real.log (ag A i j)≤2*(m:ℝ)*Real.log (1/a1 A)):
    ‖a7 (ah A:Matrix (Fin m) (Fin m) ℝ)‖ ≤
      Real.sqrt m*a1 A*4*Real.log (1/a1 A):=by
  let t:=Real.log (1/a1 A)
  have af:=ko hm A
  have a0: (2:ℝ)≤1/a1 A:=(le_div_iff₀ ha).mpr (by linarith)
  have ht: (1:ℝ)/2≤t:=eU.trans (Real.log_le_log (by norm_num) a0)
  have ab:0≤t:=by linarith
  rw [bK]
  apply Real.sqrt_le_iff.mpr
  constructor
  · change 0≤Real.sqrt m*a1 A*4*t
    positivity
  · change ∑i,∑j,(max (-(ah A i j)) 0)^2≤ (Real.sqrt m*a1 A*4*t)^2
    have q:4*t≤ (4*t)^2:=by nlinarith [mul_nonneg ab (show 0≤2*t-1 by linarith)]
    calc
      _≤4*(m:ℝ)*(a1 A)^2*t:=e9 hm A ha aa
      _=((m:ℝ)*(a1 A)^2)*(4*t):=by ring
      _≤ ((m:ℝ)*(a1 A)^2)*(4*t)^2:=mul_le_mul_of_nonneg_left q (by positivity)
      _=_:=by simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg m)];ring
end OMA.aw
end
section
open Filter OMA.ax OMA.bm
namespace OMA.aw
theorem gr:d0→cG:=by
  intro h
  refine ⟨4,by norm_num,1, ?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with m a0 hm
  intro A ha
  simpa only [pow_one,ao] using i4 hm A ha (a0 A ha)
end OMA.aw
end
section
namespace OMA.aw
noncomputable def permanent {m:ℕ} (f:Fin m→Fin m→ℝ):ℝ:=
  ∑σ:Equiv.Perm (Fin m),∏i,f i (σ i)
noncomputable def energy {m:ℕ} (f:Fin m→Fin m→ℝ):ℝ:=
  ∑i,∑j,(f i j)^4
def bh {m:ℕ} (f:Fin m→Fin m→ℝ):Prop:=
  (∀i j,0≤f i j)∧∀i,∑j,(f i j)^2=m
noncomputable def smooth {m:ℕ} (f:Fin m→Fin m→ℝ) (a b i j:Fin m):ℝ:=
  if i=a∨i=b then Real.sqrt (((f a j)^2+ (f b j)^2)/2) else f i j
end OMA.aw
end
section
namespace OMA.aw
theorem ke (m:ℕ):∃f:Fin m→Fin m→ℝ,bh f∧
    (∀g:Fin m→Fin m→ℝ,bh g→permanent g≤permanent f)∧
    (∀g:Fin m→Fin m→ℝ,bh g→permanent g=permanent f→energy f≤energy g):=by
  classical
  let S:Set (Fin m→Fin m→ℝ):={f | bh f}
  have closed:IsClosed S:=by
    have eq:S=(⋂i:Fin m,⋂j:Fin m,{f:Fin m→Fin m→ℝ | 0≤f i j})∩
        ⋂i:Fin m,{f:Fin m→Fin m→ℝ | ∑j,(f i j)^2=m}:=by
      ext f;simp [S,bh]
    rw [eq]
    apply IsClosed.inter
    · exact isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun i=>isClosed_eq (by fun_prop) continuous_const
  have a0:IsCompact S:=by
    apply (isCompact_Icc (a:=fun (_ _:Fin m)=> (0:ℝ)) (b:=fun _ _=> (m:ℝ)+1)).of_isClosed_subset closed
    intro f hf
    refine ⟨hf.1, ?_⟩
    intro i j
    have hs: (f i j)^2≤ m:=by
      rw [←hf.2 i]
      exact Finset.single_le_sum (fun k _=>sq_nonneg (f i k)) (Finset.mem_univ j)
    nlinarith [sq_nonneg (f i j- (1:ℝ)/2)]
  have nonempty:S.Nonempty:=by
    refine ⟨fun _ _=>1, ?_⟩
    constructor <;>simp
  have hp:Continuous (permanent (m:=m)):=by unfold permanent;fun_prop
  have he:Continuous (energy (m:=m)):=by unfold energy;fun_prop
  obtain ⟨x,hx,aa⟩:=a0.exists_isMaxOn nonempty hp.continuousOn
  let T:=S∩ {y | permanent y=permanent x}
  have ct:IsCompact T:=a0.inter_right (isClosed_eq hp continuous_const)
  obtain ⟨y,hy,ab⟩:=ct.exists_isMinOn ⟨x,hx,rfl⟩ he.continuousOn
  refine ⟨y,hy.1,?_,?_⟩
  · intro g hg
    rw [hy.2]
    exact aa hg
  · intro g hg af
    exact ab ⟨hg,af.trans hy.2⟩
end OMA.aw
end
section
namespace OMA.aw
private theorem k6 (x y z w:ℝ):
    x*w+y*z≤2*Real.sqrt ((x^2+y^2)/2)*Real.sqrt ((z^2+w^2)/2):=by
  have h₁:0≤ (x^2+y^2)/2:=by positivity
  have h₂:0≤ (z^2+w^2)/2:=by positivity
  apply le_of_pow_le_pow_left₀ (by decide :2≠0) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt h₁,Real.sq_sqrt h₂]
  nlinarith only [sq_nonneg (x*z-y*w)]
private theorem cQ {m:ℕ} (v:Fin m→ℝ) (a b:Fin m) (hab:a≠b):
    ∏i,v i=(v a*v b)*∏i∈ (Finset.univ.erase a).erase b,v i:=by
  rw [mul_assoc,Finset.mul_prod_erase _ _ (by simp [hab.symm]),
    Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
private theorem k8 {m:ℕ} (f:Fin m→Fin m→ℝ) (hf:∀i j,0≤f i j)
    (a b:Fin m) (hab:a≠b) (σ:Equiv.Perm (Fin m)):
    (∏i,f i (σ i))+ (∏i,f i (((Equiv.swap a b).trans σ) i))≤
      (∏i,smooth f a b i (σ i))+ (∏i,smooth f a b i (((Equiv.swap a b).trans σ) i)):=by
  classical
  let S:Finset (Fin m):=(Finset.univ.erase a).erase b
  let R:ℝ:=∏i∈S,f i (σ i)
  have off (i:Fin m) (hi:i∈S):i≠a∧i≠b:=by
    simpa [S,and_comm] using hi
  have r₁: (∏i∈S,f i (((Equiv.swap a b).trans σ) i))=R:=by
    apply Finset.prod_congr rfl
    intro i hi
    simp [Equiv.swap_apply_of_ne_of_ne (off i hi).1 (off i hi).2]
  have r₂: (∏i∈S,smooth f a b i (σ i))=R:=by
    apply Finset.prod_congr rfl
    intro i hi
    simp [smooth,(off i hi).1,(off i hi).2]
  have a0: (∏i∈S,smooth f a b i (((Equiv.swap a b).trans σ) i))=R:=by
    apply Finset.prod_congr rfl
    intro i hi
    simp [smooth,(off i hi).1,(off i hi).2,Equiv.swap_apply_of_ne_of_ne (off i hi).1 (off i hi).2]
  have hR:0≤R:=Finset.prod_nonneg (fun _ _=>hf _ _)
  rw [cQ (fun i=>f i (σ i)) a b hab,
    cQ (fun i=>f i (((Equiv.swap a b).trans σ) i)) a b hab,
    cQ (fun i=>smooth f a b i (σ i)) a b hab,
    cQ (fun i=>smooth f a b i (((Equiv.swap a b).trans σ) i)) a b hab]
  change (_*R+_* (∏i∈S,f i (((Equiv.swap a b).trans σ) i)))≤
    _* (∏i∈S,smooth f a b i (σ i))+_* (∏i∈S,smooth f a b i (((Equiv.swap a b).trans σ) i))
  rw [r₁,r₂,a0,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ hR
  simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,smooth,
    true_or,or_true,if_true]
  linarith only [k6 (f a (σ a)) (f b (σ a)) (f a (σ b)) (f b (σ b))]
theorem iE {m:ℕ} (f:Fin m→Fin m→ℝ) (hf:∀i j,0≤f i j)
    (a b:Fin m) (hab:a≠b):permanent f≤permanent (smooth f a b):=by
  classical
  have reindex (g:Fin m→Fin m→ℝ):
      (∑σ:Equiv.Perm (Fin m),∏i,g i (((Equiv.swap a b).trans σ) i))=permanent g:=by
    exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b)) (fun σ:Equiv.Perm (Fin m)=>∏i,g i (σ i))
  have a0:=Finset.sum_le_sum (s:=Finset.univ) (fun σ _=>k8 f hf a b hab σ)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,reindex,reindex] at a0
  change permanent f+permanent f≤permanent (smooth f a b)+permanent (smooth f a b) at a0
  linarith
end OMA.aw
end
section
namespace OMA.aw
theorem jl {m:ℕ} {f:Fin m→Fin m→ℝ} (hf:bh f) (a b:Fin m):
    bh (smooth f a b):=by
  constructor
  · intro i j
    by_cases h:i=a∨i=b
    · simp only [smooth,if_pos h];exact Real.sqrt_nonneg _
    · simpa [smooth,h] using hf.1 i j
  · intro i
    by_cases h:i=a∨i=b
    · have hn (j:Fin m):0≤ ((f a j)^2+(f b j)^2)/2:=by positivity
      simp only [smooth,if_pos h,Real.sq_sqrt (hn _),←Finset.sum_div,Finset.sum_add_distrib,
        hf.2 a,hf.2 b]
      ring
    · simpa [smooth,h] using hf.2 i
private theorem fx {m:ℕ} (u:Fin m→ℝ) {a b:Fin m} (hab:a≠b):
    (∑i,u i)=u a+u b+∑i∈ (Finset.univ.erase a).erase b,u i:=by
  have h₁:=Finset.add_sum_erase Finset.univ u (Finset.mem_univ a)
  have h₂:=Finset.add_sum_erase (Finset.univ.erase a) u (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)
  linarith
theorem j7 {m:ℕ} {f:Fin m→Fin m→ℝ} (hf:bh f) {a b a0:Fin m}
    (hab:a≠b) (af:f a a0≠f b a0):energy (smooth f a b)<energy f:=by
  let g:=smooth f a b
  have aa (i j:Fin m) (hi:i=a∨i=b): (g i j)^4=(((f a j)^2+(f b j)^2)/2)^2:=by
    have hn:0≤ ((f a j)^2+(f b j)^2)/2:=by positivity
    simp only [g,smooth,if_pos hi,show 4=2*2 by decide,pow_mul,Real.sq_sqrt hn]
  have ab: (∑j,((g a j)^4+ (g b j)^4))<∑j,((f a j)^4+ (f b j)^4):=by
    apply Finset.sum_lt_sum
    · intro j _
      rw [aa a j (Or.inl rfl),aa b j (Or.inr rfl)]
      nlinarith only [sq_nonneg ((f a j)^2-(f b j)^2)]
    · refine ⟨a0,Finset.mem_univ _,?_⟩
      have hs: (f a a0)^2≠ (f b a0)^2:=((pow_left_inj₀ (hf.1 a _) (hf.1 b _) two_ne_zero)).not.mpr af
      have hp:=sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
      rw [aa a a0 (Or.inl rfl),aa b a0 (Or.inr rfl)]
      nlinarith only [hp]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at ab
  change (∑i,∑j,(g i j)^4)<∑i,∑j,(f i j)^4
  rw [fx (fun i=>∑j,(g i j)^4) hab,fx (fun i=>∑j,(f i j)^4) hab]
  have an: (∑i∈ (Finset.univ.erase a).erase b,∑j,(g i j)^4)=
      ∑i∈ (Finset.univ.erase a).erase b,∑j,(f i j)^4:=by
    apply Finset.sum_congr rfl
    intro i hi
    have hn:¬ (i=a∨i=b):=not_or.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
      (Finset.mem_erase.mp hi).1⟩
    simp only [g,smooth,if_neg hn]
  linarith only [ab,an]
end OMA.aw
end
section
namespace OMA.aw
theorem i6 {m:ℕ} (w:Fin m→ℝ) (hw:∀j,0≤w j)
    (hs:∑j,(w j)^2=m):∏j,w j≤1:=by
  classical
  by_cases hz:∃j,w j=0
  · obtain ⟨j,hj⟩:=hz
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
    norm_num
  have a0 (j:Fin m):0<w j:=(hw j).lt_of_ne (fun h=>hz ⟨j,h.symm⟩)
  have aa (j:Fin m):2*Real.log (w j)≤ (w j)^2-1:=by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_sub_one_of_pos (sq_pos_of_pos (a0 j))
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>aa j)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,hs,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_self] at hsum
  apply (Real.log_nonpos_iff (Finset.prod_nonneg fun j _=>hw j)).mp
  rw [Real.log_prod (fun j _=> (a0 j).ne')]
  linarith
theorem g4 {m:ℕ} {f:Fin m→Fin m→ℝ} (hf:bh f)
    (a:Fin m) (heq:∀i j,f i j=f a j):permanent f≤ m.factorial:=by
  have row:=i6 (f a) (hf.1 a) (hf.2 a)
  have uniform (σ:Equiv.Perm (Fin m)): (∏i,f i (σ i))=∏j,f a j:=by
    calc
      _=∏i,f a (σ i):=Finset.prod_congr rfl fun i _=>heq i _
      _=_:=Equiv.prod_comp σ (f a)
  unfold permanent
  simp only [uniform,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left row (show 0≤ (m.factorial:ℝ) by positivity)
end OMA.aw
end
section
namespace OMA.aw
theorem gT {G I:Type*} [Fintype I] (S:Finset G)
    (x:G→I→ℝ) (a F:ℝ) (ha:0<a) (hx:∀g∈S,∀i,0<x g i)
    (ab: (S.card:ℝ)=a*F)
    (af:∑g∈S,(∏i,Real.sqrt (x g i))≤F):
    (∑g∈S,∑i,Real.log (x g i))≤
      2*S.card*Real.log (1/a):=by
  have aa (g:G) (hg:g∈S):
      (∑i,Real.log (x g i))/2+Real.log a≤a* (∏i,Real.sqrt (x g i))-1:=by
    have pos:∀i:I,0<Real.sqrt (x g i):=fun i=>Real.sqrt_pos.2 (hx g hg i)
    have a0:0<∏i,Real.sqrt (x g i):=Finset.prod_pos fun i _=>pos i
    have h:=Real.log_le_sub_one_of_pos (mul_pos ha a0)
    rw [Real.log_mul ha.ne' a0.ne',Real.log_prod (fun i _=> (pos i).ne')] at h
    simp_rw [Real.log_sqrt (hx g hg _).le] at h
    rw [←Finset.sum_div] at h
    linarith only [h]
  have hsum:=Finset.sum_le_sum aa
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,
    ←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  have hbound:=mul_le_mul_of_nonneg_left af ha.le
  rw [one_div,Real.log_inv]
  linarith only [hsum,hbound,ab]
end OMA.aw
end
section
namespace OMA.aw
open scoped Classical
theorem k2 {G J:Type*} [Fintype G] [Fintype J] (A:Set G) (b:G→J)
    (f:J→ℝ): (∑g∈A.toFinset,f (b g))=
    ∑j,(({g∈A | b g=j}.ncard:ℕ):ℝ)*f j:=by
  rw [←Finset.sum_fiberwise' A.toFinset b f]
  apply Finset.sum_congr rfl
  intro j _
  have sets:A.toFinset.filter (fun g=>b g=j)={g∈A | b g=j}.toFinset:=by
    ext g
    simp
  rw [sets,Finset.sum_const,nsmul_eq_mul,←Set.ncard_eq_toFinset_card']
theorem fH {m:ℕ} (A:Set (alternatingGroup (Fin m)))
    (f:Equiv.Perm (Fin m)→ℝ) (hf:∀σ,0≤f σ):
    (∑g∈A.toFinset,f g.val)≤∑σ,f σ:=by
  let e:alternatingGroup (Fin m)↪Equiv.Perm (Fin m):=⟨Subtype.val,Subtype.val_injective⟩
  have transfer: (∑g∈A.toFinset,f g.val)=∑σ∈A.toFinset.map e,f σ:=by
    rw [Finset.sum_map]
    rfl
  rw [transfer]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun σ _ _=>hf σ)
end OMA.aw
end
section
open Filter OMA.ax
namespace OMA.aw
def e6:Prop:=∀ᶠ m:ℕ in atTop,
  ∀f:Fin m→Fin m→ℝ,(∀i j,0≤f i j)→ (∀i,∑j,(f i j)^2=m)→
    ∑σ:Equiv.Perm (Fin m),(∏i,f i (σ i))≤ m.factorial
theorem gU {m:ℕ} (hm:0< m) (A:Set (alternatingGroup (Fin m)))
    (ha:0<a1 A) {g:alternatingGroup (Fin m)} (hg:g∈A) (i:Fin m):
    0<ag A i (g.val i):=by
  have a0: ({g'∈A | g'.val i=g.val i}:Set _).Nonempty:=⟨g,hg,rfl⟩
  have aa:=(Set.ncard_pos (Set.toFinite _)).mpr a0
  have ab: (0:ℝ)< ({g'∈A | g'.val i=g.val i}.ncard:ℕ):=by exact_mod_cast aa
  exact div_pos (mul_pos (by exact_mod_cast hm) ab) (cN ha)
theorem fK:e6→d0:=by
  intro ab
  filter_upwards [ab,eventually_ge_atTop 1] with m af hm
  intro A ha
  classical
  let f (i j:Fin m):=Real.sqrt (ag A i j)
  have an (i:Fin m):∑j,(f i j)^2=m:=by
    simpa only [f,Real.sq_sqrt (bz A _ _)] using dF A ha i
  have ar:=fH A (fun σ=>∏i,f i (σ i))
    (fun _=>Finset.prod_nonneg (fun _ _=>Real.sqrt_nonneg _))
  have hh:=ar.trans (af f (fun _ _=>Real.sqrt_nonneg _) an)
  have aa: (A.toFinset.card:ℝ)=a1 A*m.factorial:=by
    rw [←Set.ncard_eq_toFinset_card',a1,div_mul_cancel₀ _ (by positivity : (m.factorial:ℝ)≠0)]
  have hj:=gT A.toFinset (fun g i=>ag A i (g.val i)) (a1 A)
    (m.factorial:ℝ) ha (fun g hg i=>gU (by omega) A ha (Set.mem_toFinset.mp hg) i) aa hh
  rw [←Set.ncard_eq_toFinset_card'] at hj
  have a0: (∑i,∑j,ag A i j*Real.log (ag A i j))=
      ((m:ℝ)/A.ncard)* (∑g∈A.toFinset,∑i,Real.log (ag A i (g.val i))):=by
    rw [Finset.sum_comm (s:=A.toFinset),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [k2 A (fun g=>g.val i) (fun j=>Real.log (ag A i j)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((m:ℝ)*_/A.ncard)*_=(m/A.ncard)*(_*_)
    ring
  rw [a0]
  calc
    _≤ ((m:ℝ)/A.ncard)* (2*A.ncard*Real.log (1/a1 A)):=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _=_:=by field_simp [(cN ha).ne']
end OMA.aw
end
section
open Filter
namespace OMA.aw
theorem fO {m:ℕ} (hm:0< m) {f:Fin m→Fin m→ℝ}
    (hf:bh f):permanent f≤ m.factorial:=by
  obtain ⟨g,hg,aa,af⟩:=ke m
  let a:Fin m:=⟨0,hm⟩
  have aK (i j:Fin m):g i j=g a j:=by
    by_contra hd
    have ab:i≠a:=by rintro rfl;exact hd rfl
    have a0:=jl hg i a
    have hp:=le_antisymm (aa _ a0) (iE g hg.1 i a ab)
    exact (not_lt_of_ge (af _ a0 hp)) (j7 hg ab hd)
  exact (aa f hf).trans (g4 hg a aK)
theorem g2:e6:=by
  filter_upwards [eventually_ge_atTop 1] with m hm
  intro f a0 aa
  exact fO (by omega :0< m) ⟨a0,aa⟩
theorem dq:d0:=
  fK g2
end OMA.aw
end
theorem OMA.Green4Mixing.degree_one:OMA.b2.H2:=
  OMA.bm.fF
    (OMA.aw.gr OMA.aw.dq)
end
theorem OMA.ai.j4:OMA.aY.H2:=
  OMA.b2.main OMA.Green4Mixing.jH OMA.Green4Mixing.degree_one
end
section
open Finset OMA.aq OMA.ax OMA.bd
open scoped Classical
namespace OMA.aQ
theorem ew {m:ℕ} (hm:10≤ m) (A B D:Set (alternatingGroup (Fin m))):
    |b9 A B D-2*(a1 A*a1 B*a1 D)-2*aU A B D| ≤
      4/m*Real.sqrt (a1 A*a1 B*a1 D):=by
  let d:=(m^2+31)/32
  have scale: (m:ℝ)^2≤32*(d:ℝ):=by
    exact_mod_cast (show m^2≤32*d by dsimp [d];omega)
  have ab:dm (alternatingGroup (Fin m)) (Fin m) d:=by
    intro W hW inside aa
    have floor:=dR hm W hW aa
      (fun f hf=> (ck f).mp (inside hf))
    dsimp [d]
    omega
  let f (g:alternatingGroup (Fin m)):=bD D g.val
  let S:=∑a∈A.toFinset,∑b∈B.toFinset,f (a*b)
  have null:dD f:=by
    intro i j
    simpa only [f,OMA.bd.cell,←cL] using
      cF (by omega) D i j
  have hf:f∈br (alternatingGroup (Fin m)) (Fin m):=(ck f).mpr null
  have ebound:energy f≤D.ncard:=by
    simpa only [f,energy,←cL] using eX (by omega) D
  have a0:=dX ab f hf (fun a=>if a∈A then 1 else 0)
    (fun b=>if b∈B then 1 else 0)
  rw [cd A,cd B,du,←eY A B f] at a0
  change S^2*d≤_ at a0
  have card:2*(Fintype.card (alternatingGroup (Fin m)):ℝ)=m.factorial:=by
    exact_mod_cast dM (show 2≤ m by omega)
  have comparison:S^2*(m:ℝ)^2≤4^2*(m.factorial:ℝ)*A.ncard*B.ncard*D.ncard:=calc
    _≤S^2*(32*(d:ℝ)):=mul_le_mul_of_nonneg_left scale (sq_nonneg _)
    _=32*(S^2*d):=by ring
    _≤32*((Fintype.card (alternatingGroup (Fin m)):ℝ)*energy f*A.ncard*B.ncard):=
      mul_le_mul_of_nonneg_left a0 (by norm_num)
    _≤32*((Fintype.card (alternatingGroup (Fin m)):ℝ)*D.ncard*A.ncard*B.ncard):=by gcongr
    _=_:=by rw [←card];ring
  rw [←eO (by omega) A B D]
  change |S/(m.factorial:ℝ)^2| ≤_
  exact f2 (by positivity) (by exact_mod_cast (show 0< m by omega)) (by norm_num)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) comparison
theorem kB:OMA.b2.H1:=by
  refine ⟨4,by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 10] with m hm
  exact ew hm
end OMA.aQ
end
section
open Filter Finset Green4 OMA.al
open scoped Classical
namespace OMA.bU
def H1:Prop:=∃k:ℕ,∀ᶠ n:ℕ in atTop,
  let δ:ℝ:=1/(100*Real.log n^k)
  let mass (A:Set (alternatingGroup (Fin n))):ℝ:=
    (A.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))
  let position (d:Bool) (g:alternatingGroup (Fin n)) (x:Fin n):Fin n:=
    if d then (g⁻¹).val x else g.val x
  let star (d:Bool) (x:Fin n) (I:Set (Fin n)):Set (alternatingGroup (Fin n)):=
    {g | position d g x∈I}
  let a0 (A:Set (alternatingGroup (Fin n))) (d:Bool) (x j:Fin n):ℝ:=
    n*mass (A∩star d x {j})
  ∀S:Set (alternatingGroup (Fin n)),ProdFree S→
      (n:ℝ)^(-(2:ℝ)/3)/δ^2≤ mass S→
        ∃ (A:Set (alternatingGroup (Fin n))) (x:Fin n) (I₀:Set (Fin n)),
          (A=S∨A=S.image (·⁻¹))∧mass (A\star false x I₀)≤ mass A/200∧
          ∀j∈I₀,(n:ℝ)*δ*mass A*mass A≤a0 A false x j
def H2:Prop:=∃k:ℕ,∀ᶠ n:ℕ in atTop,
  let δ:ℝ:=1/(100*Real.log n^k)
  let mass (A:Set (alternatingGroup (Fin n))):ℝ:=
    (A.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))
  let position (d:Bool) (g:alternatingGroup (Fin n)) (x:Fin n):Fin n:=
    if d then (g⁻¹).val x else g.val x
  let star (d:Bool) (x:Fin n) (I:Set (Fin n)):Set (alternatingGroup (Fin n)):=
    {g | position d g x∈I}
  let a0 (A:Set (alternatingGroup (Fin n))) (d:Bool) (x j:Fin n):ℝ:=
    n*mass (A∩star d x {j})
  ∀A:Set (alternatingGroup (Fin n)),ProdFree A→
      (n:ℝ)^(-(2:ℝ)/3)/δ^2≤ mass A→
      ∀C⊆A,(n:ℝ)^(-(2:ℝ)/3)/δ^2< mass C→
        (∃y J,(∀j∈J,(n:ℝ)*δ*mass A*mass C≤a0 A true y j)∧
          mass A/100≤ mass (A∩star true y J))∨
        (∃y J,(∀j∈J,(n:ℝ)*δ*mass A*mass C≤a0 A false y j)∧
          mass A/100≤ mass (A∩star false y J)∧
          ∃j,(n:ℝ)*δ*mass C*mass A≤a0 C false y j)
end OMA.bU
namespace OMA.eI
private theorem c9 {G X:Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (x y:X):
    Fintype.card X* {g:G | g•x=y}.ncard=Fintype.card G:=by
  classical
  let F (v:X):={g:G//g•x=v}
  have eq (v:X):Fintype.card (F v)=Fintype.card (F y):=by
    obtain ⟨b,hb⟩:=MulAction.exists_smul_eq G v y
    exact Fintype.card_congr {
      toFun:=fun g=> ⟨b*g.1,by rw [mul_smul,g.2,hb]⟩
      invFun:=fun g=> ⟨b⁻¹*g.1,by rw [mul_smul,g.2,←hb,inv_smul_smul]⟩
      left_inv:=fun g=>Subtype.ext (inv_mul_cancel_left b g.1)
      right_inv:=fun g=>Subtype.ext (mul_inv_cancel_left b g.1)}
  have hsum:=Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g:G=>g•x))
  rw [Fintype.card_sigma] at hsum
  change (∑v:X,Fintype.card (F v))=_ at hsum
  have ey:Fintype.card (F y)={g:G | g•x=y}.ncard:=Set.fintypeCard_eq_ncard _
  simpa only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ey] using hsum
private theorem cj {n:ℕ} (hn:4≤n) (x y i j:Fin n) (a0:x≠y):
    ({g:alternatingGroup (Fin n) | g.val x=i∧g.val y=j}.ncard:ℝ)≤
      Fintype.card (alternatingGroup (Fin n))/((n:ℝ)*(n-1)):=by
  classical
  let cn {X:Type} (x y:X) (h:x≠y):Fin 2↪X:=
    { toFun:= ![x,y]
      inj':=by intro a b eq;fin_cases a<;>fin_cases b<;>simp_all }
  let G:=alternatingGroup (Fin n)
  have ab: (4:ℝ)≤n:=by exact_mod_cast hn
  have denom: (0:ℝ)< (n:ℝ)*(n-1):=mul_pos (by linarith) (by linarith)
  by_cases hij:i=j
  · subst j
    have emp: {g:G | g.val x=i∧g.val y=i}= ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun g hg=>a0 (g.val.injective (hg.1.trans hg.2.symm))
    change (({g:G | g.val x=i∧g.val y=i}).ncard:ℝ)≤_
    rw [emp,Set.ncard_empty,Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) denom.le
  have nc:Nat.card (Fin n)=n:=by simp
  let :MulAction.IsMultiplyPretransitive G (Fin n) (Nat.card (Fin n)-2):=
    alternatingGroup.isMultiplyPretransitive (Fin n)
  let :MulAction.IsMultiplyPretransitive G (Fin n) 2:=
    MulAction.isMultiplyPretransitive_of_le (n:=Nat.card (Fin n)-2) (by rw [nc];omega) (Nat.sub_le _ _)
  letI aa:MulAction.IsPretransitive G (Fin 2↪Fin n):=by
    constructor
    intro x y
    obtain ⟨g,hx,hy⟩:=(MulAction.is_two_pretransitive_iff (G:=G) (α:=Fin n)).mp
      (inferInstance:MulAction.IsMultiplyPretransitive G (Fin n) 2)
      (x.injective.ne (by decide : (0:Fin 2)≠1))
      (y.injective.ne (by decide : (0:Fin 2)≠1))
    refine ⟨g,Function.Embedding.ext (fun v=> ?_)⟩
    fin_cases v
    · exact hx
    · exact hy
  let u:=cn x y a0
  let v:=cn i j hij
  have inc: {g:G | g.val x=i∧g.val y=j}⊆ {g:G | g•u=v}:=by
    intro g hg
    apply Function.Embedding.ext
    intro a
    fin_cases a
    · exact hg.1
    · exact hg.2
  have c:=@c9 G (Fin 2↪Fin n) _ _ _ _ aa u v
  have c': (Fintype.card (Fin 2↪Fin n):ℝ)*({g:G | g•u=v}.ncard:ℝ)=Fintype.card G:=by
    exact_mod_cast c
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Nat.cast_descFactorial_two] at c'
  apply (le_div_iff₀ denom).mpr
  rw [←c',mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Set.ncard_le_ncard inc) denom.le
theorem cI {n:ℕ} (hn:4≤n) (x y:Fin n):
    ({g:alternatingGroup (Fin n) | g.val x=y}.ncard:ℝ)=
      Fintype.card (alternatingGroup (Fin n))/(n:ℝ):=by
  let :=alternatingGroup.isPretransitive_of_three_le_card (Fin n) (by simpa using (show 3≤n by omega))
  have c:=c9 (G:=alternatingGroup (Fin n)) x y
  rw [Fintype.card_fin] at c
  have a0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  apply (eq_div_iff a0.ne').mpr
  rw [mul_comm]
  exact_mod_cast c
private theorem ch {G X:Type*} [Finite G] [Fintype X] (I J:Set X)
    (F:X→X→Set G) (B:ℝ)
    (bound:∀i∈I,∀j∈J,((F i j).ncard:ℝ)≤B):
    ((⋃i∈I.toFinset,⋃j∈J.toFinset,F i j).ncard:ℝ)≤
      (I.ncard:ℝ)*(J.ncard:ℝ)*B:=by
  have h:=I.toFinset.set_ncard_biUnion_le (fun i=>⋃j∈J.toFinset,F i j)
  have a0:=h.trans (sum_le_sum (fun i _=>J.toFinset.set_ncard_biUnion_le (F i)))
  calc
    _≤ ((∑i∈I.toFinset,∑j∈J.toFinset,(F i j).ncard:ℕ):ℝ):=by exact_mod_cast a0
    _=∑i∈I.toFinset,∑j∈J.toFinset,((F i j).ncard:ℝ):=by simp
    _≤∑i∈I.toFinset,∑_j∈J.toFinset,B:=sum_le_sum fun i hi=>
      sum_le_sum fun j hj=>bound i (by simpa using hi) j (by simpa using hj)
    _=_:=by simp [Set.ncard_eq_toFinset_card',mul_assoc]
private theorem bJ {G:Type*} [Finite G] (A B C:Set G) (h:A⊆B∪C):
    (A.ncard:ℝ)≤ (B.ncard:ℝ)+(C.ncard:ℝ):=by
  exact_mod_cast (Set.ncard_le_ncard h).trans (Set.ncard_union_le B C)
theorem cT {n:ℕ} (hn:4≤n)
    (A:Set (alternatingGroup (Fin n))) (x y:Fin n) (aa:x≠y) (I J:Set (Fin n)):
    ({g∈A | g.val y∈J}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
      ({g∈A | g.val x∉I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))+
      (I.ncard:ℝ)*(J.ncard:ℝ)/((n:ℝ)*(n-1)):=by
  let G:=alternatingGroup (Fin n)
  let D:ℝ:=Fintype.card G
  let O:Set G:={g∈A | g.val x∉I}
  let M:Set G:={g∈A | g.val y∈J}
  let F (i j:Fin n):Set G:={g | g.val x=i∧g.val y=j}
  let U:=⋃i∈I.toFinset,⋃j∈J.toFinset,F i j
  have inc:M⊆O∪U:=by
    intro g hg
    by_cases h:g.val x∈I
    · right
      exact Set.mem_iUnion.mpr ⟨g.val x,Set.mem_iUnion.mpr ⟨by simpa using h,
        Set.mem_iUnion.mpr ⟨g.val y,Set.mem_iUnion.mpr ⟨by simpa using hg.2,rfl,rfl⟩⟩⟩⟩
    · exact Or.inl ⟨hg.1,h⟩
  have cover:=bJ M O U inc
  have a0:=ch I J F (D/((n:ℝ)*(n-1))) (fun i _ j _=>cj hn x y i j aa)
  have hD:0<D:=by dsimp [D];exact_mod_cast Fintype.card_pos (α:=G)
  change (M.ncard:ℝ)/D≤ (O.ncard:ℝ)/D+_
  calc
    _≤ ((O.ncard:ℝ)+ (I.ncard:ℝ)*(J.ncard:ℝ)*(D/((n:ℝ)*(n-1))))/D:=by
      apply div_le_div_of_nonneg_right _ hD.le
      exact cover.trans (add_le_add le_rfl a0)
    _=_:=by rw [add_div];congr 1;field_simp
theorem cU {n:ℕ} (hn:4≤n)
    (A:Set (alternatingGroup (Fin n))) (x y:Fin n) (I J:Set (Fin n)):
    ({g∈A | g.val.symm y∈J}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
      ({g∈A | g.val x∉I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))+
      (I.ncard:ℝ)*(J.ncard:ℝ)/((n:ℝ)*(n-1))+1/(n:ℝ):=by
  let G:=alternatingGroup (Fin n)
  let D:ℝ:=Fintype.card G
  let O:Set G:={g∈A | g.val x∉I}
  let M:Set G:={g∈A | g.val.symm y∈J}
  let V:Set G:={g | g.val x=y}
  let F (i j:Fin n):Set G:={g | x≠j∧g.val x=i∧g.val j=y}
  let U:=⋃i∈I.toFinset,⋃j∈J.toFinset,F i j
  have inc:M⊆ (O∪U)∪V:=by
    intro g hg
    by_cases h:g.val x∈I
    · by_cases a0:x=g.val.symm y
      · exact Or.inr ((congrArg g.val a0).trans (g.val.apply_symm_apply y))
      · left;right
        exact Set.mem_iUnion.mpr ⟨g.val x,Set.mem_iUnion.mpr ⟨by simpa using h,
          Set.mem_iUnion.mpr ⟨g.val.symm y,Set.mem_iUnion.mpr ⟨by simpa using hg.2,
            a0,rfl,g.val.apply_symm_apply y⟩⟩⟩⟩
    · exact Or.inl (Or.inl ⟨hg.1,h⟩)
  have hD:0<D:=by dsimp [D];exact_mod_cast Fintype.card_pos (α:=G)
  have af: (4:ℝ)≤n:=by exact_mod_cast hn
  have ab:=ch I J F (D/((n:ℝ)*(n-1))) (by
    intro i _ j _
    by_cases hj:x=j
    · have emp:F i j= ∅ :=Set.eq_empty_iff_forall_notMem.mpr fun g hg=>hg.1 hj
      rw [emp,Set.ncard_empty,Nat.cast_zero]
      exact div_nonneg hD.le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    · have incl:F i j⊆ {g:G | g.val x=i∧g.val j=y}:=fun _ hg=>hg.2
      exact (show ((F i j).ncard:ℝ)≤_ by exact_mod_cast Set.ncard_le_ncard incl).trans
        (cj hn x j i y hj))
  have cover:=bJ M (O∪U) V inc
  have aa:=bJ (O∪U) O U (fun _ hg=>hg)
  have single: (V.ncard:ℝ)=D/n:=cI hn x y
  change (M.ncard:ℝ)/D≤ (O.ncard:ℝ)/D+_+_
  calc
    _≤ (((O.ncard:ℝ)+ (I.ncard:ℝ)*(J.ncard:ℝ)*(D/((n:ℝ)*(n-1))))+D/n)/D:=by
      apply div_le_div_of_nonneg_right _ hD.le
      exact cover.trans (add_le_add (aa.trans (add_le_add le_rfl ab)) single.le)
    _=_:=by rw [add_div,add_div];congr 1<;>field_simp
end OMA.eI
open OMA.eI
namespace OMA.bU
theorem main:H1→H2→OMA.aY.H1:=by
  classical
  let mass {n:ℕ} (A:Set (alternatingGroup (Fin n))):ℝ:=
    (A.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))
  let position {n:ℕ} (d:Bool) (g:alternatingGroup (Fin n)) (x:Fin n):Fin n:=
    if d then (g⁻¹).val x else g.val x
  let star {n:ℕ} (d:Bool) (x:Fin n) (I:Set (Fin n)):Set (alternatingGroup (Fin n)):=
    {g | position d g x∈I}
  let a0 {n:ℕ} (A:Set (alternatingGroup (Fin n))) (d:Bool) (x j:Fin n):ℝ:=
    n*mass (A∩star d x {j})
  let aa {n:ℕ} (A:Set (alternatingGroup (Fin n))) (d:Bool) (x:Fin n) (t:ℝ):Set (Fin n):=
    {j | t≤a0 A d x j}
  have ek {n:ℕ} (A:Set (alternatingGroup (Fin n))) (d:Bool) (x j:Fin n)
      {t:ℝ} (ht:0<t):a0 (A\star d x (aa A d x t)) d x j<t:=by
    by_cases hj:j∈aa A d x t
    · have fw: (A\star d x (aa A d x t))∩star d x {j}= ∅ :=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro g ⟨⟨_,hg⟩,aN⟩
        change position d g x=j at aN
        apply hg
        change position d g x∈aa A d x t
        rwa [aN]
      simpa [a0,fw,mass] using ht
    · have heq: (A\star d x (aa A d x t))∩star d x {j}=A∩star d x {j}:=by
        ext g
        constructor
        · exact fun h=> ⟨h.1.1,h.2⟩
        · rintro ⟨hA,aN⟩
          change position d g x=j at aN
          exact ⟨⟨hA,fun hg=>hj (aN▸hg)⟩,aN⟩
      simpa only [a0,heq] using (lt_of_not_ge hj:a0 A d x j<t)
  have eB {n:ℕ} (A S T:Set (alternatingGroup (Fin n))):
      mass (A∩T)≤ mass (A\S)+mass (S∩T):=by
    have incl:A∩T⊆ (A\S)∪ (S∩T):=by
      rintro g ⟨hg,ht⟩
      by_cases hs:g∈S
      · exact Or.inr ⟨hs,ht⟩
      · exact Or.inl ⟨hg,hs⟩
    unfold mass
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Set.ncard_le_ncard incl).trans (Set.ncard_union_le _ _)
  have eA {N δ α γ:ℝ} (hN:0<N) (hd:0<δ) (ab:δ≤1)
      (an:N^(-(2:ℝ)/3)/δ^2≤α) (ct:N^(-(2:ℝ)/3)/δ^2<γ):
      N^(-(1:ℝ)/3)<N*δ*γ*α:=by
    let u:=N^(-(2:ℝ)/3)
    have hu:0<u:=Real.rpow_pos_of_pos hN _
    have small:u≤u/δ^2:=(le_div_iff₀ (sq_pos_of_pos hd)).mpr
      (mul_le_of_le_one_right hu.le (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr ab)]))
    have cf:u≤δ*(u/δ^2):=by
      rw [show δ*(u/δ^2)=u/δ by field_simp]
      exact (le_div_iff₀ hd).mpr (mul_le_of_le_one_right hu.le ab)
    have h₁:u<δ*γ:=cf.trans_lt (mul_lt_mul_of_pos_left ct hd)
    have h₂:u≤α:=small.trans an
    calc
      N^(-(1:ℝ)/3)=N*(u*u):=by
        dsimp [u]
        rw [←Real.rpow_add hN,←Real.rpow_one_add' hN.le (by norm_num)]
        norm_num
      _<N*((δ*γ)*u):=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h₁ hu) hN
      _≤N*((δ*γ)*α):=by gcongr;exact hu.le.trans h₁.le
      _=_:=by ring
  have ei {n:ℕ} (A:Set (alternatingGroup (Fin n))) (x:Fin n)
      (I₀:Set (Fin n)) {t τ:ℝ} (ht:0<t)
      (eligible:Bool→Fin n→Set (Fin n)→Prop)
      (separated:∀d y J,eligible d y J→ (d=true∨y≠x)→
        mass (A\star false x I₀)+mass (star false x I₀∩star d y J)< mass A/100)
      (triple:∀C⊆A,τ< mass C→
        (∃y J,eligible true y J∧mass A/100≤ mass (A∩star true y J))∨
        (∃y J,eligible false y J∧mass A/100≤ mass (A∩star false y J)∧
          ∃j,t≤a0 C false y j)):
      ∃I:Set (Fin n),mass (A\star false x I)≤τ∧
        ∀j∈I,t≤a0 A false x j:=by
    let I:=aa A false x t
    let C:=A\star false x I
    refine ⟨I, ?_,fun _ h=>h⟩
    by_contra! ar
    have d6 (d y J) (he:eligible d y J) (ca:d=true∨y≠x):
        mass (A∩star d y J)< mass A/100:=
      (eB A (star false x I₀) (star d y J)).trans_lt (separated d y J he ca)
    rcases triple C Set.sdiff_subset ar with ⟨y,J,he,aW⟩ | ⟨y,J,he,aW,j,hj⟩
    · exact (d6 true y J he (Or.inl rfl)).not_ge aW
    · have hy:y=x:=by
        by_contra hy
        exact (d6 false y J he (Or.inr hy)).not_ge aW
      subst y
      exact (ek A false x j ht).not_ge hj
  have es {n:ℕ} (hn:3≤n) (A:Set (alternatingGroup (Fin n))) (x j:Fin n):
      a0 A false x j=({π∈A | π.val x=j}.ncard:ℝ)/
        Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x):=by
    change (n:ℝ)* (({π∈A | π.val x=j}.ncard:ℝ)/_)=_
    rw [dU hn x]
    field_simp
  have eb {n:ℕ} (hn:3≤n)
      (A:Set (alternatingGroup (Fin n))) (x:Fin n) (I₀:Set (Fin n))
      {δ:ℝ} (hz:0<δ) (h8:δ≤1)
      (an: (n:ℝ)^(-(2:ℝ)/3)/δ^2≤ mass A)
      (eligible:Bool→Fin n→Set (Fin n)→Prop)
      (separated:∀d y J,eligible d y J→ (d=true∨y≠x)→
        mass (A\star false x I₀)+mass (star false x I₀∩star d y J)< mass A/100)
      (triple:∀C⊆A,(n:ℝ)^(-(2:ℝ)/3)/δ^2< mass C→
        (∃y J,eligible true y J∧mass A/100≤ mass (A∩star true y J))∨
        (∃y J,eligible false y J∧mass A/100≤ mass (A∩star false y J)∧
         ∃j,(n:ℝ)*δ*mass C*mass A≤a0 C false y j)):
      ∃I:Set (Fin n),
        (∀j∈I,(n:ℝ)^(-(1:ℝ)/3)≤ ({π∈A | π.val x=j}.ncard:ℝ)/
          Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x))∧
        ({π∈A | π.val x∉I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
          (n:ℝ)^(-(2:ℝ)/3)/δ^2:=by
    have dN:0< (n:ℝ):=by exact_mod_cast (show 0<n by omega)
    obtain ⟨I,small,ar⟩:=ei A x I₀
      (Real.rpow_pos_of_pos dN (-(1:ℝ)/3)) eligible separated (by
        intro C hC aS
        rcases triple C hC aS with hinv | ⟨y,J,he,aW,j,hj⟩
        · exact Or.inl hinv
        · exact Or.inr ⟨y,J,he,aW,j,(eA dN hz h8 an aS).le.trans hj⟩)
    refine ⟨I,fun j hj=> ?_,small⟩
    exact (ar j hj).trans_eq (es hn A x j)
  have ej {n:ℕ} (A:Set (alternatingGroup (Fin n)))
      (d:Bool) (x:Fin n) (J:Set (Fin n)) (e:ℝ)
      (dense:∀j∈J,e≤a0 A d x j):
      J.ncard*e≤n*mass A:=by
    classical
    let f (g:alternatingGroup (Fin n)):=position d g x
    have h3 (j:Fin n): (A∩star d x {j}).ncard=
        (A.toFinset.filter (fun g=>f g=j)).card:=by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext g
      simp [star,f]
    have hF: (∑j∈J.toFinset,(A∩star d x {j}).ncard)≤A.ncard:=by
      simp_rw [h3]
      rw [sum_card_fiberwise_eq_card_filter,Set.ncard_eq_toFinset_card' A]
      exact card_le_card (filter_subset _ _)
    calc
      _=∑_j∈J.toFinset,e:=by simp [Set.ncard_eq_toFinset_card']
      _≤∑j∈J.toFinset,a0 A d x j:=
        sum_le_sum fun j hj=>dense j (by simpa using hj)
      _=(n:ℝ)* (((∑j∈J.toFinset,(A∩star d x {j}).ncard:ℕ):ℝ)/
          Fintype.card (alternatingGroup (Fin n))):=by
        simp [a0,mass,mul_sum,sum_div]
      _≤_:=by
        unfold mass
        gcongr
  have ec {n:ℕ} (hn:4≤n)
      (A:Set (alternatingGroup (Fin n))) (d:Bool) (x y:Fin n) (I J:Set (Fin n))
      {δ:ℝ} (hd:0<δ) (ab:δ≤1/100)
      (ha: (n:ℝ)^(-(2:ℝ)/3)/δ^2≤ mass A)
      (hI:∀i∈I,(n:ℝ)*δ*mass A*((n:ℝ)^(-(2:ℝ)/3)/δ^2)≤a0 A false x i)
      (hJ:∀j∈J,(n:ℝ)*δ*mass A*((n:ℝ)^(-(2:ℝ)/3)/δ^2)≤a0 A d y j):
      (I.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1))+1/(n:ℝ)< mass A/200:=by
    let N:ℝ:=n
    let q:=N^(-(2:ℝ)/3)
    have hM:4≤N:=by dsimp [N];exact_mod_cast hn
    have hN:0<N:=by linarith
    have hq:0<q:=Real.rpow_pos_of_pos hN _
    change q/δ^2≤ mass A at ha
    have hp:0< mass A:=lt_of_lt_of_le (div_pos hq (sq_pos_of_pos hd)) ha
    have h0:q≤ mass A*δ^2:=(div_le_iff₀ (sq_pos_of_pos hd)).mp ha
    have df {k c} {L:Set (Fin n)}
        (hf:∀j∈L,N*δ*mass A*(q/δ^2)≤a0 A k c j):
        (L.ncard:ℝ)≤δ/q:=by
      have h:=ej A k c L _ hf
      change (L.ncard:ℝ)*(N*δ*mass A*(q/δ^2))≤N*mass A at h
      have eq:N*δ*mass A*(q/δ^2)=(N*mass A)*(q/δ):=by field_simp
      rw [eq,←mul_assoc,mul_comm (L.ncard:ℝ),mul_assoc] at h
      have h': (L.ncard:ℝ)*(q/δ)≤1:=le_of_mul_le_mul_left (by simpa using h) (mul_pos hN hp)
      rw [←mul_div_assoc] at h'
      exact (le_div_iff₀ hq).mpr (by simpa using (div_le_iff₀ hd).mp h')
    have h9:=mul_le_mul (df hI) (df hJ) (Nat.cast_nonneg _) (div_nonneg hd.le hq.le)
    have hpow:N^2*q^3=1:=by
      dsimp [q]
      rw [←Real.rpow_natCast N 2,←Real.rpow_natCast _ 3,←Real.rpow_mul hN.le,
        ←Real.rpow_add hN]
      norm_num
    have h5:0<N*(N-1):=mul_pos hN (by linarith)
    have hB: (I.ncard:ℝ)*J.ncard/(N*(N-1))≤2*δ^2*q:=by
      apply (div_le_iff₀ h5).mpr
      apply h9.trans
      rw [div_mul_div_comm]
      apply (div_le_iff₀ (mul_pos hq hq)).mpr
      have h7:N^2≤2*N*(N-1):=by nlinarith [mul_nonneg hN.le (show 0≤N-2 by linarith)]
      have cf:=mul_le_mul_of_nonneg_right h7 (show 0≤δ^2*q^3 by positivity)
      calc
        δ*δ=N^2*q^3*δ^2:=by rw [hpow];ring
        _=N^2*(δ^2*q^3):=by ring
        _≤ (2*N*(N-1))*(δ^2*q^3):=cf
        _=2*δ^2*q*(N*(N-1))*(q*q):=by ring
    have hE:1/N≤q:=by
      rw [one_div,←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have dP:δ^2≤1/10000:=by nlinarith [mul_nonneg (sub_nonneg.mpr ab) (show 0≤1/100+δ by linarith)]
    change (I.ncard:ℝ)*J.ncard/(N*(N-1))+1/N< mass A/200
    have qs:=h0.trans (mul_le_mul_of_nonneg_left dP hp.le)
    have hK:=mul_le_mul_of_nonneg_right dP hq.le
    linarith
  have ea {n:ℕ} (hn:4≤n)
      (A:Set (alternatingGroup (Fin n))) (x:Fin n) (I₀:Set (Fin n))
      {δ:ℝ} (hd:0<δ) (ab:δ≤1/100)
      (ha: (n:ℝ)^(-(2:ℝ)/3)/δ^2≤ mass A)
      (af:mass (A\star false x I₀)≤ mass A/200)
      (core:∀j∈I₀,(n:ℝ)*δ*mass A*mass A≤a0 A false x j)
      (shared:∀C⊆A,(n:ℝ)^(-(2:ℝ)/3)/δ^2< mass C→
        (∃y J,(∀j∈J,(n:ℝ)*δ*mass A*mass C≤a0 A true y j)∧
          mass A/100≤ mass (A∩star true y J))∨
        (∃y J,(∀j∈J,(n:ℝ)*δ*mass A*mass C≤a0 A false y j)∧
          mass A/100≤ mass (A∩star false y J)∧
          ∃j,(n:ℝ)*δ*mass C*mass A≤a0 C false y j)):
      ∃I:Set (Fin n),
        (∀j∈I,(n:ℝ)^(-(1:ℝ)/3)≤ ({π∈A | π.val x=j}.ncard:ℝ)/
          Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x))∧
        ({π∈A | π.val x∉I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
          (n:ℝ)^(-(2:ℝ)/3)/δ^2:=by
    let τ:=(n:ℝ)^(-(2:ℝ)/3)/δ^2
    let base:=(n:ℝ)*δ*mass A
    let eligible (d:Bool) (y:Fin n) (J:Set (Fin n)):=
      ∀j∈J,base*τ≤a0 A d y j
    have aS:0≤ mass A:=by unfold mass;positivity
    have dL:0≤base:=by dsimp [base];positivity
    have hI:eligible false x I₀:=fun j hj=>
      (mul_le_mul_of_nonneg_left ha dL).trans (core j hj)
    refine eb (by omega) A x I₀ hd (by linarith) ha eligible ?_ ?_
    · intro d y J hj ca
      have h4:=ec hn A d x y I₀ J hd ab ha hI hj
      let S:=star false x I₀
      have empty: {g∈S | g.val x∉I₀}= ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun g h=>h.2 h.1
      have hr:mass (S∩star d y J)≤
          (I₀.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1))+1/(n:ℝ):=by
        cases d with
        | false=>
          have hv:x≠y:=(ca.resolve_left (by decide)).symm
          have aP:=cT hn S x y hv I₀ J
          rw [empty,Set.ncard_empty,Nat.cast_zero,zero_div,zero_add] at aP
          exact aP.trans (le_add_of_nonneg_right (by positivity))
        | true=>
          have aP:=cU hn S x y I₀ J
          rw [empty,Set.ncard_empty,Nat.cast_zero,zero_div,zero_add] at aP
          exact aP
      have small:=hr.trans_lt h4
      dsimp [S] at small
      linarith only [small,af]
    · intro C hC ar
      have scale:=mul_le_mul_of_nonneg_left ar.le dL
      rcases shared C hC ar with ⟨y,J,hj,bW⟩ | ⟨y,J,hj,bW,cell⟩
      · exact Or.inl ⟨y,J,(fun j h=>scale.trans (hj j h)),bW⟩
      · exact Or.inr ⟨y,J,(fun j h=>scale.trans (hj j h)),bW,cell⟩
  let bc (n:ℕ) (δ:ℝ):Prop:=
    ∀S:Set (alternatingGroup (Fin n)),ProdFree S→
      (n:ℝ)^(-(2:ℝ)/3)/δ^2≤ mass S→
        ∃ (A:Set (alternatingGroup (Fin n))) (x:Fin n) (I₀:Set (Fin n)),
          (A=S∨A=S.image (·⁻¹))∧mass (A\star false x I₀)≤ mass A/200∧
          ∀j∈I₀,(n:ℝ)*δ*mass A*mass A≤a0 A false x j
  let bP (n:ℕ) (δ:ℝ):Prop:=
    ∀A:Set (alternatingGroup (Fin n)),ProdFree A→
      (n:ℝ)^(-(2:ℝ)/3)/δ^2≤ mass A→
      ∀C⊆A,(n:ℝ)^(-(2:ℝ)/3)/δ^2< mass C→
        (∃y J,(∀j∈J,(n:ℝ)*δ*mass A*mass C≤a0 A true y j)∧
          mass A/100≤ mass (A∩star true y J))∨
        (∃y J,(∀j∈J,(n:ℝ)*δ*mass A*mass C≤a0 A false y j)∧
          mass A/100≤ mass (A∩star false y J)∧
          ∃j,(n:ℝ)*δ*mass C*mass A≤a0 C false y j)
  have dW (k:ℕ)
      (af:∀ᶠ n:ℕ in atTop,bc n (1/(100*Real.log n^k)))
      (shared:∀ᶠ n:ℕ in atTop,bP n (1/(100*Real.log n^k))):
      OMA.aY.H1:=by
    refine ⟨10000,by norm_num,k*2, ?_⟩
    have bS:∀ᶠ n:ℕ in atTop,1≤Real.log n:=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
        (eventually_ge_atTop 1)
    have ho:=c8 10000 (k*2)
      (show -(2:ℝ)/3< -(33:ℝ)/50 by norm_num)
    filter_upwards [eventually_ge_atTop 4,bS,ho,af,shared] with n hn ba h6 hc hs
    intro S hS aS
    let δ:ℝ:=1/(100*Real.log n^k)
    have hpow:1≤Real.log n^k:=one_le_pow₀ ba
    have hd:0<δ:=by dsimp [δ];positivity
    have ab:δ≤1/100:=by
      dsimp [δ]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have normalize: (n:ℝ)^(-(2:ℝ)/3)/δ^2=10000*Real.log n^(k*2)*(n:ℝ)^(-(2:ℝ)/3):=by
      dsimp [δ]
      rw [pow_mul]
      norm_num [div_pow]
      ring_nf <;>simp
    have da: (n:ℝ)^(-(2:ℝ)/3)/δ^2≤ mass S:=normalize.le.trans (h6.le.trans aS)
    obtain ⟨A,x,I₀,hA,cr,core⟩:=hc S hS da
    have hf:ProdFree A:=by
      rcases hA with rfl | rfl
      · exact hS
      · exact OMA.bg.cz hS
    have hh:mass A=mass S:=by
      rcases hA with rfl | rfl
      · rfl
      · simp only [mass,Set.ncard_image_of_injective _ inv_injective]
    have dc:=da.trans_eq hh.symm
    obtain ⟨I,aa,small⟩:=ea hn A x I₀ hd ab dc cr core
      (hs A hf dc)
    exact ⟨A,x,I,hA,aa,small.trans_eq normalize⟩
  have d1 {n:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b):
      (n:ℝ)^(-(2:ℝ)/3)/b^2≤ (n:ℝ)^(-(2:ℝ)/3)/a^2:=by
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha)
    gcongr
  have floor_monotone {n:ℕ} {a b A C:ℝ} (hab:a≤b) (hA:0≤A) (hC:0≤C):
      (n:ℝ)*a*A*C≤ (n:ℝ)*b*A*C:=by gcongr
  have eC {n:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
      (af:bc n b):bc n a:=by
    intro S hS an
    obtain ⟨A,x,I,hA,cr,core⟩:=af S hS ((d1 ha hab).trans an)
    have h:0≤ mass A:=by unfold mass;positivity
    exact ⟨A,x,I,hA,cr,fun j hj=> (floor_monotone hab h h).trans (core j hj)⟩
  have eD {n:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
      (shared:bP n b):bP n a:=by
    intro A hA an C sub ct
    have dS:=d1 (n:=n) ha hab
    have h:0≤ mass A:=by unfold mass;positivity
    have g:0≤ mass C:=by unfold mass;positivity
    have f:=floor_monotone (n:=n) hab h g
    have f':=floor_monotone (n:=n) hab g h
    rcases shared A hA (dS.trans an) C sub (dS.trans_lt ct) with ⟨y,J,hj,sz⟩ | ⟨y,J,hj,sz,j,cell⟩
    · exact Or.inl ⟨y,J,fun j t=>f.trans (hj j t),sz⟩
    · exact Or.inr ⟨y,J,(fun j t=>f.trans (hj j t)),sz,j,f'.trans cell⟩
  have ey
      (af:∃k:ℕ,∀ᶠ n:ℕ in atTop,bc n (1/(100*Real.log n^k)))
      (shared:∃k:ℕ,∀ᶠ n:ℕ in atTop,bP n (1/(100*Real.log n^k))):
      OMA.aY.H1:=by
    obtain ⟨k,hk⟩:=af
    obtain ⟨l,hl⟩:=shared
    have bS:∀ᶠ n:ℕ in atTop,1≤Real.log n:=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
        (eventually_ge_atTop 1)
    have dec {n i j:ℕ} (hH:1≤Real.log n) (le:i≤j):
        1/(100*Real.log n^j)≤1/(100*Real.log n^i):=by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    refine dW (max k l) ?_ ?_
    · filter_upwards [hk,bS] with n h ba
      exact eC (by positivity) (dec ba (le_max_left _ _)) h
    · filter_upwards [hl,bS] with n h ba
      exact eD (by positivity) (dec ba (le_max_right _ _)) h
  exact ey
end OMA.bU
end
section
namespace OMA.al
open Finset
theorem e5 {ι:Type*} [Fintype ι] (v u:ι→ℝ) {ζ T:ℝ}
    (aS:0≤ζ) (a0:∑j,(v j+u j)=T)
    (hv:∀j,0≤v j∧v j≤ (1-ζ)*T)
    (hu:∀j,0≤u j∧u j≤ (1-ζ)*T):
    ∑j,(v j^2+u j^2+v j*u j)≤ (1-ζ*(1-ζ))*T^2:=by
  classical
  by_cases ab: (univ:Finset ι).Nonempty
  · obtain ⟨i,hi,af⟩:=exists_max_image univ (fun j=>v j+u j) ab
    have aa (j:ι):0≤v j+u j:=add_nonneg (hv j).1 (hu j).1
    have hT:0≤T:=a0▸sum_nonneg (fun j _=>aa j)
    have aP:v i+u i≤T:=a0▸single_le_sum (fun j _=>aa j) hi
    have an:v i*u i≤∑j,v j*u j:=
      single_le_sum (fun j _=>mul_nonneg (hv j).1 (hu j).1) hi
    have aN:∑j,(v j+u j)^2≤ (v i+u i)*T:=by
      rw [←a0,mul_sum]
      apply sum_le_sum
      intro j hj
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (af j hj) (aa j)
    have ar: (∑j,(v j^2+u j^2+v j*u j))+∑j,v j*u j=
        ∑j,(v j+u j)^2:=by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun j _=>by ring
    calc
      _≤ (v i+u i)*T-v i*u i:=by linarith only [ar,aN,an]
      _≤_:=by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hv i).2) (sub_nonneg.mpr (hu i).2),
          mul_nonneg (mul_nonneg aS hT) (sub_nonneg.mpr aP)]
  · have h:=not_nonempty_iff_eq_empty.mp ab
    simp only [h,sum_empty] at a0⊢
    simp [←a0]
theorem kO {ι:Type*} [Fintype ι] (v u:ι→ℝ) {ζ:ℝ}
    (aa:0≤ζ) (a0:∑j,(v j+u j)=1)
    (hv:∀j,0≤v j∧v j≤1-ζ)
    (hu:∀j,0≤u j∧u j≤1-ζ):
    ∑j,(v j^2+u j^2+v j*u j)≤1-ζ*(1-ζ):=by
  simpa only [one_pow,mul_one] using e5 v u aa a0
    (by simpa only [mul_one] using hv) (by simpa only [mul_one] using hu)
theorem js {ι:Type*} [Fintype ι] (v u:ι→ℝ) {ζ T:ℝ}
    (a0:0≤ζ) (aa:ζ≤1/2) (ab:∑j,(v j+u j)=T)
    (hv:∀j,0≤v j∧v j≤ (1-ζ)*T)
    (hu:∀j,0≤u j∧u j≤ (1-ζ)*T):
    ∑j,(v j^2+u j^2+v j*u j)≤ (1-ζ/2)*T^2:=by
  apply (e5 v u a0 ab hv hu).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_nonneg a0 (sub_nonneg.mpr aa)]
end OMA.al
end
section
open Finset
namespace OMA.al
variable {ι:Type*} [Fintype ι] [Nonempty ι]
theorem iG (v u:ι→ℝ) (hv:∀i,0≤v i) (hu:∀i,0≤u i)
    {T:ℝ} (hT:∑i,(v i+u i)=T):
    ∃i,2*∑j,(v j^2+u j^2+v j*u j)≤T* (T+max (v i) (u i)):=by
  classical
  obtain ⟨i,hi,an⟩:=exists_max_image univ (fun j=>max (v j) (u j)) univ_nonempty
  let M:=max (v i) (u i)
  have a0 (j):v j≤M:=(le_max_left _ _).trans (an j (mem_univ _))
  have aa (j):u j≤M:=(le_max_right _ _).trans (an j (mem_univ _))
  have af:v i+u i≤T:=hT▸single_le_sum (fun j _=>add_nonneg (hv j) (hu j)) hi
  have ar:M≤T:=max_le ((le_add_of_nonneg_right (hu i)).trans af)
    ((le_add_of_nonneg_left (hv i)).trans af)
  have hM:0≤M:=(hv i).trans (a0 i)
  have tn:0≤T:=hM.trans ar
  refine ⟨i, ?_⟩
  change _≤T* (T+M)
  by_cases aN:2*M≤T
  · calc
      2*∑j,(v j^2+u j^2+v j*u j)=
        ∑j,2*(v j^2+u j^2+v j*u j):=mul_sum ..
      _≤∑j,(3*M)*(v j+u j):=by
        apply sum_le_sum
        intro j _
        nlinarith only [mul_le_mul_of_nonneg_right (a0 j) (hv j),
          mul_le_mul_of_nonneg_right (aa j) (hu j),
          mul_le_mul_of_nonneg_right (a0 j) (hu j),
          mul_le_mul_of_nonneg_right (aa j) (hv j)]
      _=(3*M)*T:=by rw [←mul_sum,hT]
      _≤_:=by nlinarith only [mul_nonneg tn (sub_nonneg.mpr aN)]
  · have tp:0<T:=by linarith
    let ζ:=(T-M)/T
    have hz:0≤ζ:=div_nonneg (sub_nonneg.mpr ar) tn
    have aP:ζ≤1/2:=(div_le_iff₀ tp).mpr (by linarith)
    have ab: (1-ζ)*T=M:=by dsimp [ζ];field_simp;ring
    have he:=js v u hz aP hT
      (fun j=> ⟨hv j,ab.symm▸a0 j⟩)
      (fun j=> ⟨hu j,ab.symm▸aa j⟩)
    calc
      _≤2* ((1-ζ/2)*T^2):=by linarith only [he]
      _=T*(T+M):=by dsimp [ζ];field_simp;ring
theorem g7 (v u:ι→ℝ) (hv:∀i,0≤v i) (hu:∀i,0≤u i)
    {R ε η:ℝ} (hR:0<R) (hε:0≤ε) (hη:0≤η)
    (mass:∑i,(v i+u i)≤ (1+η)*R)
    (a0: (1-ε)*R^2≤∑i,(v i^2+u i^2+v i*u i)):
    ∃i,(1-2*ε-3*η)*R≤v i∨ (1-2*ε-3*η)*R≤u i:=by
  let T:=∑i,(v i+u i)
  obtain ⟨i,ab⟩:=iG v u hv hu (show ∑i,(v i+u i)=T from rfl)
  refine ⟨i,le_max_iff.mp ?_⟩
  let M:=max (v i) (u i)
  have tn:0≤T:=sum_nonneg fun j _=>add_nonneg (hv j) (hu j)
  have mn:0≤M:=(hv i).trans (le_max_left _ _)
  have pos:0< (1+η)*R:=by positivity
  have upper:T*(T+M)≤ ((1+η)*R)*((1+η)*R+M):=
    mul_le_mul mass (by dsimp [T];linarith only [mass]) (add_nonneg tn mn) pos.le
  by_contra! strict
  have aa:=mul_lt_mul_of_pos_left (add_lt_add_right strict ((1+η)*R)) pos
  have squeeze:2*((1-ε)*R^2)< ((1+η)*R)*((1+η)*R+(1-2*ε-3*η)*R):=
    ((mul_le_mul_of_nonneg_left a0 (by norm_num : (0:ℝ)≤2)).trans (ab.trans upper)).trans_lt aa
  nlinarith only [squeeze,mul_nonneg (mul_nonneg hε hη) (sq_nonneg R),
    mul_nonneg (sq_nonneg η) (sq_nonneg R)]
theorem iu (v u:ι→ℝ) (hv:∀i,0≤v i) (hu:∀i,0≤u i)
    {N α ε η:ℝ} (hN:0<N) (ar:0<α) (hε:0≤ε) (an:ε≤1) (hη:0≤η)
    (mass:∑i,(v i+u i)≤ (1+η)*(N*α))
    (aa: (1-ε)*((N-1)*α)^2≤∑i,(v i^2+u i^2+v i*u i)):
    ∃i,(1-2*ε-3*η-4/N)*(N*α)≤v i∨ (1-2*ε-3*η-4/N)*(N*α)≤u i:=by
  have ab: (1-ε)*((N-1)*α)^2- (1-(ε+2/N))*(N*α)^2=
      (2*ε*N+ (1-ε))*α^2:=by field_simp;ring
  have nonneg:0≤ (2*ε*N+ (1-ε))*α^2:=
    mul_nonneg (add_nonneg (by positivity) (sub_nonneg.mpr an)) (sq_nonneg _)
  have af: (1-(ε+2/N))*(N*α)^2≤∑i,(v i^2+u i^2+v i*u i):=by
    linarith only [ab,nonneg,aa]
  obtain ⟨i,h⟩:=g7 v u hv hu (mul_pos hN ar)
    (add_nonneg hε (by positivity :0≤2/N)) hη mass af
  have a0:1-2*(ε+2/N)-3*η=1-2*ε-3*η-4/N:=by ring
  rw [a0] at h
  exact ⟨i,h⟩
end OMA.al
end
section
open Finset OMA.ax
open scoped Classical
namespace OMA.ai
variable {n:ℕ}
private theorem jV {G:Type*} [Fintype G] (A:Set G) (f:G→Fin n) (J:Finset (Fin n)):
    (∑j∈J,{g∈A | f g=j}.ncard)={g∈A | f g∈J}.ncard:=by
  classical
  let S:Set G:={g∈A | f g∈J}
  have h:=card_eq_sum_card_fiberwise (f:=f) (s:=S.toFinset) (t:=J)
    (fun g hg=> (Set.mem_toFinset.mp hg).2)
  rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at h
  rw [h]
  apply sum_congr rfl
  intro j hj
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext g
  simp only [S,Set.mem_toFinset,Finset.mem_filter,Set.mem_setOf_eq]
  aesop
noncomputable def b0 (A:Set (alternatingGroup (Fin n)))
    (f:alternatingGroup (Fin n)→Fin n) (j:Fin n):ℝ:=
  ((n:ℝ)-1)/n* (({g∈A | f g=j}.ncard:ℝ)/ (n-1).factorial-a1 A)
theorem kM (A:Set (alternatingGroup (Fin n))) (i j:Fin n):
    b0 A (fun g=>g.val i) j=ah A i j:=rfl
theorem j8 (A:Set (alternatingGroup (Fin n))) (i j:Fin n):
    b0 A (fun g=>g.val.symm i) j=ah A j i:=by
  have a0: {g∈A | g.val.symm i=j}={g∈A | g.val j=i}:=by
    ext g
    change (g∈A∧g.val.symm i=j)↔ (g∈A∧g.val j=i)
    rw [g.val.symm_apply_eq]
    constructor <;>rintro ⟨h,e⟩<;>exact ⟨h,e.symm⟩
  unfold b0 ah
  rw [a0]
theorem cy (hn:0<n) (A:Set (alternatingGroup (Fin n)))
    (f:alternatingGroup (Fin n)→Fin n) (J:Finset (Fin n)):
    ∑j∈J,b0 A f j=
      ((n:ℝ)-1)* (a1 {g∈A | f g∈J}- (J.card:ℝ)/n*a1 A):=by
  classical
  have fac: (n.factorial:ℝ)=n* ((n-1).factorial:ℝ):=by
    exact_mod_cast (show n.factorial=n*(n-1).factorial by
      cases n with | zero=>omega | succ k=>simp [Nat.factorial_succ])
  have nz: (n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have df: ((n-1).factorial:ℝ)≠0:=by positivity
  simp only [b0,←Finset.mul_sum,Finset.sum_sub_distrib,
    ←Finset.sum_div,Finset.sum_const,nsmul_eq_mul,←Nat.cast_sum,jV]
  unfold a1
  rw [fac]
  field_simp
theorem fG (hn:1≤n) (A:Set (alternatingGroup (Fin n)))
    (f:alternatingGroup (Fin n)→Fin n) (J:Finset (Fin n)) {κ:ℝ}
    (a0: (1-κ)*((n:ℝ)*a1 A)≤∑j∈J,b0 A f j):
    a1 {g∈A | f g∉J}≤κ*a1 A:=by
  have af: (1:ℝ)≤n:=by exact_mod_cast hn
  have aa: (0:ℝ)<n:=by linarith
  have an:0≤a1 A:=by unfold a1;positivity
  have sn:0≤a1 {g∈A | f g∈J}:=by unfold a1;positivity
  rw [cy (by omega) A f J] at a0
  have ab:0≤ ((n:ℝ)-1)*((J.card:ℝ)/n*a1 A):=
    mul_nonneg (sub_nonneg.mpr af) (mul_nonneg (by positivity) an)
  have inside: (n:ℝ)*((1-κ)*a1 A)≤ (n:ℝ)*a1 {g∈A | f g∈J}:=by
    nlinarith only [a0,ab,sn]
  have card:=Set.ncard_inter_add_ncard_sdiff_eq_ncard A {g | f g∈J}
  have mass:a1 {g∈A | f g∈J}+a1 {g∈A | f g∉J}=a1 A:=by
    unfold a1
    rw [←add_div,←Nat.cast_add]
    exact congrArg (fun k:ℕ=> (k:ℝ)/n.factorial) card
  linarith only [le_of_mul_le_mul_left inside aa,mass]
end OMA.ai
end
section
open Filter Finset OMA.ax OMA.aw
namespace OMA.ai
noncomputable def aM (x:ℝ):ℝ:=x*Real.log x-x+1
theorem bX {x:ℝ} (hx:0≤x):0≤aM x:=by
  unfold aM
  linarith [sq_nonneg (max (1-x) 0),e4 hx]
theorem j6 {x:ℝ} (hx:0≤x):
    (x-1)^2≤2*(x+1)*aM x:=by
  let r:=Real.sqrt x
  have hr:0≤r:=Real.sqrt_nonneg _
  have a0:r^2=x:=Real.sq_sqrt hx
  have aa:Real.log x=2*Real.log r:=by rw [←a0,Real.log_pow];norm_num
  have hd: (r-1)^2≤aM x:=by
    have h:=mul_nonneg (show 0≤2*r by positivity) (bX hr)
    unfold aM at h⊢
    rw [aa,←a0]
    nlinarith only [h]
  calc
    _=(r+1)^2*(r-1)^2:=by rw [←a0];ring
    _≤2*(x+1)*aM x:=mul_le_mul (by nlinarith [sq_nonneg (r-1)])
      hd (sq_nonneg _) (by positivity)
theorem gM {b a x:ℝ} (hb:0≤b) (a0:b≤a) (hx:0≤x):
    (b*(x-1))^2≤2*a*(b*(x-1)+2*a)*aM x:=by
  have ha:=hb.trans a0
  calc
    _=b^2*(x-1)^2:=by ring
    _≤b^2*(2*(x+1)*aM x):=
      mul_le_mul_of_nonneg_left (j6 hx) (sq_nonneg _)
    _=(2*b*(b*(x+1)))*aM x:=by ring
    _≤ (2*a*(b*(x-1)+2*a))*aM x:=by
      apply mul_le_mul_of_nonneg_right _ (bX hx)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
theorem eJ {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m)))
    (ha:0<a1 A) (i j:Fin m):
    (ah A i j)^2≤
      2*a1 A*(ah A i j+2*a1 A)*aM (ag A i j):=by
  have a0: (2:ℝ)≤ m:=by exact_mod_cast hm
  have pos:0≤ ((m:ℝ)-1)/m:=div_nonneg (by linarith) (by linarith)
  have one: ((m:ℝ)-1)/m≤1:=(div_le_one (by linarith)).mpr (by linarith)
  rw [d5 hm A ha]
  exact gM (mul_nonneg pos ha.le)
    (mul_le_of_le_one_left ha.le one) (bz A i j)
theorem k1 {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m)))
    (ha:0<a1 A) (i j:Fin m) (h:a1 A≤ah A i j):
    ah A i j≤6*a1 A*aM (ag A i j):=by
  have a0:=eJ hm A ha i j
  have scale:2*a1 A*(ah A i j+2*a1 A)≤
      6*a1 A*ah A i j:=by nlinarith only [mul_le_mul_of_nonneg_left h ha.le]
  have bound:=a0.trans (mul_le_mul_of_nonneg_right scale (bX (bz A i j)))
  apply le_of_mul_le_mul_right _ (ha.trans_le h)
  nlinarith only [bound]
theorem gA {m:ℕ} (A:Set (alternatingGroup (Fin m)))
    (ha:0<a1 A):
    (∑i,∑j,aM (ag A i j))=∑i,∑j,ag A i j*Real.log (ag A i j):=by
  apply Finset.sum_congr rfl
  intro i _
  simp only [aM,Finset.sum_add_distrib,Finset.sum_sub_distrib,dF A ha i]
  simp
noncomputable def fh {m:ℕ} (A:Set (alternatingGroup (Fin m))) (ε:ℝ):ℝ:=by
  classical exact ∑i,∑j,if ah A i j≤ε then (ah A i j)^2 else 0
noncomputable def cR {m:ℕ} (A:Set (alternatingGroup (Fin m))) (ε:ℝ):ℝ:=by
  classical exact ∑i,∑j,if ε≤ah A i j then ah A i j else 0
theorem eP:∀ᶠ m:ℕ in atTop,∀ (A:Set (alternatingGroup (Fin m))) (ε:ℝ),
    0<a1 A→a1 A≤ε→
    fh A ε≤12*(m:ℝ)*a1 A*ε*Real.log (1/a1 A)∧
    cR A ε≤12*(m:ℝ)*a1 A*Real.log (1/a1 A):=by
  classical
  filter_upwards [dq,eventually_ge_atTop 2] with m a0 hm
  intro A ε ha he
  have aa:=ha.le.trans he
  have e:=a0 A ha
  rw [←gA A ha] at e
  constructor
  · calc
      _≤∑i,∑j,(6*a1 A*ε)*aM (ag A i j):=by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · apply (eJ hm A ha i j).trans
          apply mul_le_mul_of_nonneg_right _ (bX (bz A i j))
          nlinarith only [mul_le_mul_of_nonneg_left h ha.le,mul_le_mul_of_nonneg_left he ha.le]
        · exact mul_nonneg (by positivity) (bX (bz A i j))
      _=(6*a1 A*ε)*(∑i,∑j,aM (ag A i j)):=by simp_rw [←Finset.mul_sum]
      _≤ (6*a1 A*ε)*(2*m*Real.log (1/a1 A)):=
        mul_le_mul_of_nonneg_left e (by positivity)
      _=_:=by ring
  · calc
      _≤∑i,∑j,(6*a1 A)*aM (ag A i j):=by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · exact k1 hm A ha i j (he.trans h)
        · exact mul_nonneg (by positivity) (bX (bz A i j))
      _=(6*a1 A)*(∑i,∑j,aM (ag A i j)):=by simp_rw [←Finset.mul_sum]
      _≤ (6*a1 A)*(2*m*Real.log (1/a1 A)):=
        mul_le_mul_of_nonneg_left e (by positivity)
      _=_:=by ring
end OMA.ai
end
section
open Finset Filter OMA.ax
namespace OMA.ai
theorem ks {ι:Type*} [Fintype ι] (p q:ι→ℝ) (hp:∀i,0≤p i)
    (hq:∀i,0≤q i) {s t:ℝ} (hs:0≤ s) (ht:0≤t):
    ∑i,p i*q i≤
      (∑i,(if s<p i then p i else 0)*(if t<q i then q i else 0))+
      s*(∑i,q i)+t*(∑i,p i):=by
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h₁ h₂ h₂
  · nlinarith only [mul_nonneg hs (hq i),mul_nonneg ht (hp i)]
  · simp only [mul_zero,zero_add]
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h₂) (hp i),mul_nonneg hs (hq i)]
  · simp only [zero_mul,zero_add]
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h₁) (hq i),mul_nonneg ht (hp i)]
  · simp only [zero_mul,zero_add]
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h₁) (hq i),mul_nonneg ht (hp i)]
noncomputable def av {m:ℕ} (A:Set (alternatingGroup (Fin m))) (ε:ℝ)
    (transpose:Bool) (i:Fin m):ℝ:=∑j,if transpose then
      (if ε≤ah A j i then ah A j i else 0)
    else (if ε≤ah A i j then ah A i j else 0)
theorem jF {m:ℕ} (A:Set (alternatingGroup (Fin m))) (ε:ℝ) (b:Bool):
    ∑i,av A ε b i=cR A ε:=by
  cases b
  · simp [av,cR]
  · simp only [av,ite_true,cR];exact Finset.sum_comm
theorem cH {m:ℕ} (A:Set (alternatingGroup (Fin m))) {ε:ℝ}
    (hε:0≤ε) (b:Bool) (i:Fin m):0≤av A ε b i:=by
  apply Finset.sum_nonneg
  intro j _
  split_ifs with h h₁ h₂<;>first | exact le_rfl | exact hε.trans h₁ | exact hε.trans h₂
theorem i9:∀ᶠ m:ℕ in atTop,
    ∀ (A B:Set (alternatingGroup (Fin m))) (ε η s t:ℝ) (a0 aa:Bool),
    0<a1 A→a1 A≤ε→0<a1 B→a1 B≤η→
    0≤ s→0≤t→
    let p:=av A ε a0
    let q:=av B η aa
    (∑i,p i*q i)≤ (∑i,(if s<p i then p i else 0)*(if t<q i then q i else 0))+
      s*(12*m*a1 B*Real.log (1/a1 B))+
      t*(12*m*a1 A*Real.log (1/a1 A)):=by
  filter_upwards [eP] with m ab
  intro A B ε η s t a0 aa hA he hB hη hs ht
  dsimp only
  apply (ks _ _ (cH A (hA.le.trans he) a0)
    (cH B (hB.le.trans hη) aa) hs ht).trans
  simp only [jF]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ab B η hB hη).2 hs))
    (mul_le_mul_of_nonneg_left (ab A ε hA he).2 ht)
end OMA.ai
end
section
open Finset OMA.ax OMA.al
open scoped Classical
namespace OMA.ai
variable {n:ℕ}
def aA (b:Bool) (i:Fin n) (g:alternatingGroup (Fin n)):Fin n:=
  if b then g.val.symm i else g.val i
noncomputable def b1 (A:Set (alternatingGroup (Fin n))) (t:ℝ)
    (b:Bool) (i:Fin n):Finset (Fin n):=
  univ.filter fun j=>t≤b0 A (aA b i) j
theorem c7 (A:Set (alternatingGroup (Fin n))) (t:ℝ)
    (b:Bool) (i:Fin n):av A t b i=
    ∑j∈b1 A t b i,b0 A (aA b i) j:=by
  have fw (j):b0 A (aA false i) j=ah A i j:=rfl
  have iv (j):b0 A (aA true i) j=ah A j i:=
    j8 A i j
  cases b<;>simp [av,b1,Finset.sum_filter,fw,iv]
noncomputable def a5 (A:Set (alternatingGroup (Fin n))) (t s:ℝ)
    (b:Bool) (i:Fin n):ℝ:=
  if s<av A t b i then av A t b i else 0
theorem bV (A:Set (alternatingGroup (Fin n))) {t:ℝ} (s:ℝ)
    (ht:0≤t) (b:Bool) (i:Fin n):0≤a5 A t s b i:=by
  unfold a5
  split<;>first | exact cH A ht b i | exact le_rfl
theorem dz (A:Set (alternatingGroup (Fin n))) {t:ℝ} (s:ℝ)
    (ht:0≤t) (b:Bool) (i:Fin n):a5 A t s b i≤av A t b i:=by
  unfold a5
  split<;>first | exact le_rfl | exact cH A ht b i
theorem jP (hn:1≤n) (A:Set (alternatingGroup (Fin n)))
    {t s ε η:ℝ} (ht:0≤t) (hA:0<a1 A)
    (hε:0≤ε) (ab:ε≤1) (hη:0≤η)
    (mass:∑i,(a5 A t s false i+a5 A t s true i)≤
      (1+η)*((n:ℝ)*a1 A))
    (a0: (1-ε)*(((n:ℝ)-1)*a1 A)^2≤∑i,
      (a5 A t s false i^2+a5 A t s true i^2+
        a5 A t s false i*a5 A t s true i)):
    ∃ (b:Bool) (i:Fin n),
      a1 {g∈A | aA b i g∉b1 A t b i}≤
        (2*ε+3*η+4/n)*a1 A:=by
  letI:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  have hN: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  obtain ⟨i,aa⟩:=iu _ _
    (bV A s ht false) (bV A s ht true)
    hN hA hε ab hη mass a0
  have extract (b) (h: (1-2*ε-3*η-4/n)*((n:ℝ)*a1 A)≤a5 A t s b i):
      a1 {g∈A | aA b i g∉b1 A t b i}≤
        (2*ε+3*η+4/n)*a1 A:=by
    apply fG hn A (aA b i) (b1 A t b i)
    rw [←c7,show 1-(2*ε+3*η+4/n)=1-2*ε-3*η-4/n by ring]
    exact h.trans (dz A s ht b i)
  rcases aa with fwd | inv
  · exact ⟨false,i,extract false fwd⟩
  · exact ⟨true,i,extract true inv⟩
end OMA.ai
end
section
open Finset
namespace OMA.ai
variable {ι:Type*} [Fintype ι]
def aZ (v w:ι→ℝ):ℝ:=∑i,v i*w i
theorem d9 (v w:ι→ℝ) (hv:∀i,0≤v i) (hw:∀i,0≤w i)
    {s t:ℝ} (hs:0≤ s) (ht:0≤t) (small:∀i,v i≤ s∨w i≤t):
    aZ v w≤ s* (∑i,w i)+t* (∑i,v i):=by
  unfold aZ
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rcases small i with h | h
  · nlinarith only [mul_le_mul_of_nonneg_right h (hw i),mul_nonneg ht (hv i)]
  · nlinarith only [mul_le_mul_of_nonneg_left h (hv i),mul_nonneg hs (hw i)]
theorem fS (af ar cf cr:ι→ℝ)
    (aN:∀i,0≤af i) (ab:∀i,0≤ar i) (aP:∀i,0≤cf i)
    (aS:∀i,0≤cr i) {P R:ℝ} (hp:0<P) (hr:0<R)
    (an:∑i,(af i+ar i)≤2*P) (a0:∑i,(cf i+cr i)≤2*R)
    (aW:P^2*R/2≤
      P*aZ ar cr+R*aZ af ar+P*aZ af cf):
    (∃i,P/100<ar i)∨ (∃i,P/100<af i∧R/100<cf i):=by
  rw [sum_add_distrib] at an a0
  by_contra! fail
  have inverse:=fun i=>fail.1 i
  have bP (i:ι):af i≤P/100∨cf i≤R/100:=
    or_iff_not_imp_left.mpr fun hi=>fail.2 i (lt_of_not_ge hi)
  have ae:=d9 ar cr ab aS (s:=P/100) (t:=0)
    (by positivity) le_rfl (fun i=>Or.inl (inverse i))
  have aa:=d9 af ar aN ab (s:=0) (t:=P/100)
    le_rfl (by positivity) (fun i=>Or.inr (inverse i))
  have ac:=d9 af cf aN aP (s:=P/100) (t:=R/100)
    (by positivity) (by positivity) bP
  have sa:∑i,af i≤2*P:=by linarith only [an,sum_nonneg fun i (_:i∈univ)=>ab i]
  have sc:∑i,cf i≤2*R:=by linarith only [a0,sum_nonneg fun i (_:i∈univ)=>aS i]
  have sr:∑i,cr i≤2*R:=by linarith only [a0,sum_nonneg fun i (_:i∈univ)=>aP i]
  have be:aZ ar cr≤P*R/50:=by nlinarith only [ae,mul_le_mul_of_nonneg_left sr hp.le]
  have ba:aZ af ar≤P^2/50:=by nlinarith only [aa,mul_le_mul_of_nonneg_left sa hp.le]
  have bc:aZ af cf≤P*R/25:=by
    nlinarith only [ac,mul_le_mul_of_nonneg_left sc hp.le,mul_le_mul_of_nonneg_left sa hr.le]
  nlinarith only [aW,mul_le_mul_of_nonneg_left be hp.le,mul_le_mul_of_nonneg_left ba hr.le,
    mul_le_mul_of_nonneg_left bc hp.le,mul_pos (sq_pos_of_pos hp) hr]
end OMA.ai
end
section
open Finset OMA.ax
open scoped Classical
namespace OMA.ai
variable {n:ℕ}
noncomputable def a8 (A:Set (alternatingGroup (Fin n))):ℝ:=
  (A.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))
theorem b3 (hn:2≤n) (A:Set (alternatingGroup (Fin n))):
    a8 A=2*a1 A:=by
  letI:Nontrivial (Fin n):=Fin.nontrivial_iff_two_le.mpr hn
  have card:2*Fintype.card (alternatingGroup (Fin n))=n.factorial:=by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] using
      two_mul_nat_card_alternatingGroup (α:=Fin n)
  have a0: (2:ℝ)*Fintype.card (alternatingGroup (Fin n))=n.factorial:=by exact_mod_cast card
  unfold a8 a1
  rw [←a0]
  field_simp
theorem cD (hn:2≤n) (A:Set (alternatingGroup (Fin n))) (t:ℝ)
    (b:Bool) (i j:Fin n) (hj:j∈b1 A t b i):
    2*t≤ (n:ℝ)*a8 {g∈A | aA b i g=j}:=by
  have hN:1≤ (n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have a0:0≤a1 A:=by unfold a1;positivity
  let V:={g∈A | aA b i g=j}
  have x0:0≤a1 V:=by unfold a1;positivity
  have aa:=cy (by omega :0<n) A (aA b i) {j}
  simp only [sum_singleton,card_singleton,Nat.cast_one,Finset.mem_singleton] at aa
  have z:=(Finset.mem_filter.mp hj).2
  change t≤b0 A (aA b i) j at z
  change b0 A (aA b i) j=((n:ℝ)-1)*(a1 V-1/n*a1 A) at aa
  rw [b3 hn]
  change 2*t≤ (n:ℝ)*(2*a1 V)
  have ab:0≤ ((n:ℝ)-1)*(1/n*a1 A):=
    mul_nonneg (sub_nonneg.mpr hN) (mul_nonneg (by positivity) a0)
  nlinarith only [z,aa,ab,x0]
theorem eR (hn:2≤n) (A:Set (alternatingGroup (Fin n))) {t s:ℝ}
    (ht:0≤t) (b:Bool) (i:Fin n) (af: (n:ℝ)*a1 A/100<a5 A t s b i):
    a8 A/100≤a8 {g∈A | aA b i g∈b1 A t b i}:=by
  let J:=b1 A t b i
  have hN:1≤ (n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have pos: (0:ℝ)<n:=by linarith
  have aa:=af.trans_le (dz A s ht b i)
  rw [c7,cy (by omega :0<n)] at aa
  let V:={g∈A | aA b i g∈J}
  have v0:0≤a1 V:=by unfold a1;positivity
  have a0:0≤a1 A:=by unfold a1;positivity
  have ab:0≤ ((n:ℝ)-1)*((J.card:ℝ)/n*a1 A):=
    mul_nonneg (sub_nonneg.mpr hN) (mul_nonneg (by positivity) a0)
  change (n:ℝ)*a1 A/100< ((n:ℝ)-1)*(a1 V- (J.card:ℝ)/n*a1 A) at aa
  have inside: (n:ℝ)*(a1 A/100)≤ (n:ℝ)*a1 V:=by nlinarith only [aa,ab,v0]
  rw [b3 hn,b3 hn]
  change 2*a1 A/100≤2*a1 V
  linarith only [le_of_mul_le_mul_left inside pos]
theorem iY (A:Set (alternatingGroup (Fin n))) {t s:ℝ}
    (ht:0≤t) (b:Bool) (i:Fin n) (a0:0<a5 A t s b i):
    (b1 A t b i).Nonempty:=by
  have h:=a0.trans_le (dz A s ht b i)
  rw [c7] at h
  by_contra! empty
  rw [empty,sum_empty] at h
  exact h.false
def cq {n:ℕ} (A:Set (alternatingGroup (Fin n))) (t s:ℝ):Prop:=
  ∑i,(a5 A t s false i+a5 A t s true i)≤2*((n:ℝ)*a1 A)
def c3 {n:ℕ} (A C:Set (alternatingGroup (Fin n))) (ta sa tc sc:ℝ):Prop:=
  let P:=(n:ℝ)*a1 A
  let R:=(n:ℝ)*a1 C
  P^2*R/2≤P*aZ (a5 A ta sa true) (a5 C tc sc true)+
    R*aZ (a5 A ta sa false) (a5 A ta sa true)+
    P*aZ (a5 A ta sa false) (a5 C tc sc false)
theorem kz (A C:Set (alternatingGroup (Fin n))) (ta sa tc sc:ℝ)
    (h: (n:ℝ)^2*a1 A^2*a1 C/2≤
      a1 A*aZ (a5 A ta sa true) (a5 C tc sc true)+
      a1 C*aZ (a5 A ta sa false) (a5 A ta sa true)+
      a1 A*aZ (a5 A ta sa false) (a5 C tc sc false)):
    c3 A C ta sa tc sc:=by
  dsimp only [c3]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n:0≤ (n:ℝ))]
theorem jE (hn:2≤n) (A C:Set (alternatingGroup (Fin n))) {ta sa tc sc κ:ℝ}
    (ha:0<a1 A) (hc:0<a1 C) (a0:0≤ta) (aa:0≤tc)
    (ka:κ≤2*ta) (kc:κ≤2*tc) (af:cq A ta sa) (an:cq C tc sc)
    (ol:c3 A C ta sa tc sc):
    (∃ (i:Fin n) (J:Set (Fin n)),(∀j∈J,κ≤ (n:ℝ)*a8 {g∈A | aA true i g=j})∧
      a8 A/100≤a8 {g∈A | aA true i g∈J})∨
    (∃ (i:Fin n) (J:Set (Fin n)),(∀j∈J,κ≤ (n:ℝ)*a8 {g∈A | aA false i g=j})∧
      a8 A/100≤a8 {g∈A | aA false i g∈J}∧
      ∃j,κ≤ (n:ℝ)*a8 {g∈C | aA false i g=j}):=by
  have ab:0< (n:ℝ):=by exact_mod_cast (show 0<n by omega)
  rcases fS _ _ _ _ (bV A sa a0 false)
    (bV A sa a0 true) (bV C sc aa false)
    (bV C sc aa true) (mul_pos ab ha) (mul_pos ab hc) af an ol
    with ⟨i,h⟩ | ⟨i,h,hc'⟩
  · exact Or.inl ⟨i,(b1 A ta true i:Set (Fin n)),
      fun j hj=>ka.trans (cD hn A ta true i j hj),eR hn A a0 true i h⟩
  · obtain ⟨j,hj⟩:=iY C aa false i ((by positivity :0< (n:ℝ)*a1 C/100).trans hc')
    exact Or.inr ⟨i,(b1 A ta false i:Set (Fin n)),
      fun j hj=>ka.trans (cD hn A ta false i j hj),eR hn A a0 false i h,
      j,kc.trans (cD hn C tc false i j hj)⟩
end OMA.ai
end
section
open Finset OMA.ax
open scoped Classical
namespace OMA.ai
variable {n:ℕ}
def c4 (b:Bool) (A:Set (alternatingGroup (Fin n))):
    Set (alternatingGroup (Fin n)):=if b then (·⁻¹) '' A else A
theorem ff (b:Bool) (A:Set (alternatingGroup (Fin n))):
    a8 (c4 b A)=a8 A:=by
  cases b<;>simp [c4,a8,Set.ncard_image_of_injective _ inv_injective]
theorem eN (b:Bool) (A:Set (alternatingGroup (Fin n))) (i:Fin n)
    (P:Fin n→Prop):
    a8 {g∈c4 b A | P (g.val i)}=a8 {g∈A | P (aA b i g)}:=by
  cases b with
  | false=>rfl
  | true=>
    have a0: {g∈c4 true A | P (g.val i)}=(·⁻¹) '' {g∈A | P (aA true i g)}:=by
      ext g
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hp⟩
        exact ⟨x,⟨hx,hp⟩,rfl⟩
      · rintro ⟨x,⟨hx,hp⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,hp⟩
    unfold a8
    rw [a0,Set.ncard_image_of_injective _ inv_injective]
theorem jy (hn:2≤n) (A:Set (alternatingGroup (Fin n))) {t s ε η κ:ℝ}
    (ht:0≤t) (ha:0<a1 A) (hε:0≤ε) (ab:ε≤1) (hη:0≤η)
    (small:2*ε+3*η+4/n≤1/200) (hk:κ≤2*t)
    (mass:∑i,(a5 A t s false i+a5 A t s true i)≤
      (1+η)*((n:ℝ)*a1 A))
    (a0: (1-ε)*(((n:ℝ)-1)*a1 A)^2≤∑i,
      (a5 A t s false i^2+a5 A t s true i^2+
        a5 A t s false i*a5 A t s true i)):
    ∃ (T:Set (alternatingGroup (Fin n))) (i:Fin n) (J:Set (Fin n)),
      (T=A∨T=(·⁻¹) '' A)∧a8 {g∈T | g.val i∉J}≤a8 T/200∧
      ∀j∈J,κ≤ (n:ℝ)*a8 {g∈T | g.val i=j}:=by
  obtain ⟨b,i,aa⟩:=jP (by omega) A ht ha hε ab hη mass a0
  let J:=b1 A t b i
  refine ⟨c4 b A,i,(J:Set (Fin n)),?_,?_,?_⟩
  · cases b<;>simp [c4]
  · rw [ff,eN b A i (fun x=>x∉ (J:Set (Fin n)))]
    rw [b3 hn,b3 hn]
    change 2*a1 {g∈A | aA b i g∉J}≤2*a1 A/200
    linarith only [aa,mul_le_mul_of_nonneg_right small ha.le]
  · intro j hj
    rw [eN b A i (fun x=>x=j)]
    exact hk.trans (cD hn A t b i j hj)
end OMA.ai
end
section
open Filter Finset Green4 OMA.ax
open scoped Classical
namespace OMA.ai
def dE (n:ℕ) (δ:ℝ):Prop:=
  ∀A:Set (alternatingGroup (Fin n)),ProdFree A→ (n:ℝ)^(-(2:ℝ)/3)/δ^2≤a8 A→
    ∃t s ε η:ℝ,0≤t∧0≤ε∧ε≤1∧0≤η∧2*ε+3*η+4/n≤1/200∧
      (n:ℝ)*δ*a8 A*a8 A≤2*t∧
      ∑i,(a5 A t s false i+a5 A t s true i)≤ (1+η)*((n:ℝ)*a1 A)∧
      (1-ε)*(((n:ℝ)-1)*a1 A)^2≤∑i,
        (a5 A t s false i^2+a5 A t s true i^2+
          a5 A t s false i*a5 A t s true i)
def dx (n:ℕ) (δ:ℝ):Prop:=
  ∀A:Set (alternatingGroup (Fin n)),ProdFree A→ (n:ℝ)^(-(2:ℝ)/3)/δ^2≤a8 A→
    ∀C⊆A,(n:ℝ)^(-(2:ℝ)/3)/δ^2<a8 C→
      ∃ta sa tc sc:ℝ,0≤ta∧0≤tc∧
        (n:ℝ)*δ*a8 A*a8 C≤2*ta∧ (n:ℝ)*δ*a8 A*a8 C≤2*tc∧
        cq A ta sa∧cq C tc sc∧c3 A C ta sa tc sc
private theorem d8 {n:ℕ} (hn:2≤n) {δ:ℝ} (hd:0<δ)
    (A:Set (alternatingGroup (Fin n))) (h: (n:ℝ)^(-(2:ℝ)/3)/δ^2≤a8 A):
    0<a1 A:=by
  have np:0< (n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have positive:=(div_pos (Real.rpow_pos_of_pos np (-(2:ℝ)/3)) (sq_pos_of_pos hd)).trans_le h
  rw [b3 hn] at positive
  linarith
theorem ib (k:ℕ) (aa:∀ᶠ n:ℕ in atTop,dE n (1/(100*Real.log n^k))):
    OMA.bU.H1:=by
  refine ⟨k,?_⟩
  filter_upwards [aa,eventually_ge_atTop 2] with n aK hn
  let δ:ℝ:=1/(100*Real.log n^k)
  have aN:0<Real.log n:=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hd:0<δ:=by dsimp [δ];positivity
  dsimp only
  intro S pf hs
  obtain ⟨t,s,ε,η,ht,he,ar,hη,small,af,pack,ol⟩:=aK S pf hs
  obtain ⟨T,i,J,a0,ab,fib⟩:=jy hn S ht (d8 hn hd S hs)
    he ar hη small af pack ol
  have an:a8 T=a8 S:=by
    rcases a0 with h | h
    · rw [h]
    · rw [h]
      exact ff true S
  refine ⟨T,i,J,a0,ab,?_⟩
  intro j hj
  change (n:ℝ)*δ*a8 T*a8 T≤_
  rw [an]
  exact fib j hj
theorem iq (k:ℕ) (a0:∀ᶠ n:ℕ in atTop,dx n (1/(100*Real.log n^k))):
    OMA.bU.H2:=by
  refine ⟨k,?_⟩
  filter_upwards [a0,eventually_ge_atTop 2] with n aK hn
  let δ:ℝ:=1/(100*Real.log n^k)
  have an:0<Real.log n:=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hd:0<δ:=by dsimp [δ];positivity
  dsimp only
  intro A pf ha C sub hc
  obtain ⟨ta,sa,tc,sc,ab,af,ka,kc,pa,pc,ol⟩:=aK A pf ha C sub hc
  have prod:=jE hn A C (d8 hn hd A ha)
    (d8 hn hd C (le_of_lt hc)) ab af ka kc pa pc ol
  rcases prod with inv | ⟨i,J,eligible,aa,j,cell⟩
  · exact Or.inl inv
  · refine Or.inr ⟨i,J,eligible,aa,j,?_⟩
    change (n:ℝ)*δ*a8 C*a8 A≤_
    rw [show (n:ℝ)*δ*a8 C*a8 A=(n:ℝ)*δ*a8 A*a8 C by ring]
    exact cell
theorem g5
    (self:∃k:ℕ,∀ᶠ n:ℕ in atTop,dE n (1/(100*Real.log n^k)))
    (a0:∃k:ℕ,∀ᶠ n:ℕ in atTop,dx n (1/(100*Real.log n^k))):
    OMA.aY.H1:=by
  obtain ⟨k,hk⟩:=self
  obtain ⟨l,hl⟩:=a0
  exact OMA.bU.main (ib k hk) (iq l hl)
end OMA.ai
end
section
namespace OMA.al
variable {G X:Type*} [Group G] [MulAction G X]
def dG (S:Set G) (i j:X):Set G:={g | g∈S∧g•i=j}
def dw (S:Set G) (x:X) (a b:G):Set (MulAction.stabilizer G x):=
  {u | b* (u:G)*a⁻¹∈S}
def ir (S:Set G) (x:X) (a b:G):
    dw S x a b≃dG S (a•x) (b•x) where
  toFun u:=⟨b*(u.val:G)*a⁻¹,u.property,by
    have fix: (u.val:G)•x=x:=u.val.property
    simp only [mul_smul,inv_smul_smul,fix]⟩
  invFun g:=⟨⟨b⁻¹*g.val*a,by
    have hg:g.val• (a•x)=b•x:=g.property.2
    change ((b⁻¹*g.val)*a)•x=x
    rw [mul_smul,mul_smul,hg,inv_smul_smul]⟩,by
    change b*(b⁻¹*g.val*a)*a⁻¹∈S
    simpa only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using g.property.1⟩
  left_inv u:=by
    apply Subtype.ext
    apply Subtype.ext
    change b⁻¹*(b*(u.val:G)*a⁻¹)*a=(u.val:G)
    simp [mul_assoc]
  right_inv g:=by
    apply Subtype.ext
    change b*(b⁻¹*g.val*a)*a⁻¹=g.val
    simp [mul_assoc]
theorem i8 (S:Set G) (x:X) (a b:G):
    (dw S x a b).ncard=(dG S (a•x) (b•x)).ncard:=
  Set.ncard_congr' (ir S x a b)
end OMA.al
end
section
namespace OMA.al
open Finset
open scoped Classical
private theorem c9 {G X:Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (x y:X):
    Fintype.card X* {g:G | g•x=y}.ncard=Fintype.card G:=by
  classical
  obtain ⟨b,hb⟩:=MulAction.exists_smul_eq G x y
  have h:=i8 (Set.univ:Set G) x (1:G) b
  have h':Nat.card (MulAction.stabilizer G x)={g:G | g•x=y}.ncard:=by
    simpa [dw,dG,hb] using h
  letI:=Fintype.ofFinite (MulAction.orbit G x)
  letI:=Fintype.ofFinite (MulAction.stabilizer G x)
  have orbit:Fintype.card (MulAction.orbit G x)=Fintype.card X:=by
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,MulAction.orbit_eq_univ,Set.ncard_univ]
    exact Nat.card_eq_fintype_card
  simpa only [orbit,←Nat.card_eq_fintype_card (α:=MulAction.stabilizer G x),h'] using
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
private def cn {X:Type*} (x y:X) (h:x≠y):Fin 2↪X where
  toFun:= ![x,y]
  inj':=by intro a b eq;fin_cases a<;>fin_cases b<;>simp_all
private theorem cj {n:ℕ} (hn:4≤n) (x y i j:Fin n) (a0:x≠y):
    ({g:alternatingGroup (Fin n) | g.val x=i∧g.val y=j}.ncard:ℝ)≤
      Fintype.card (alternatingGroup (Fin n))/((n:ℝ)*(n-1)):=by
  classical
  let G:=alternatingGroup (Fin n)
  have ab: (4:ℝ)≤n:=by exact_mod_cast hn
  have denom: (0:ℝ)< (n:ℝ)*(n-1):=mul_pos (by linarith) (by linarith)
  by_cases hij:i=j
  · subst j
    have emp: {g:G | g.val x=i∧g.val y=i}= ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun g hg=>a0 (g.val.injective (hg.1.trans hg.2.symm))
    change (({g:G | g.val x=i∧g.val y=i}).ncard:ℝ)≤_
    rw [emp,Set.ncard_empty,Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) denom.le
  have nc:Nat.card (Fin n)=n:=by simp
  let :MulAction.IsMultiplyPretransitive G (Fin n) (Nat.card (Fin n)-2):=
    alternatingGroup.isMultiplyPretransitive (Fin n)
  let :MulAction.IsMultiplyPretransitive G (Fin n) 2:=
    MulAction.isMultiplyPretransitive_of_le (n:=Nat.card (Fin n)-2) (by rw [nc];omega) (Nat.sub_le _ _)
  letI aa:MulAction.IsPretransitive G (Fin 2↪Fin n):=by
    constructor
    intro x y
    obtain ⟨g,hx,hy⟩:=(MulAction.is_two_pretransitive_iff (G:=G) (α:=Fin n)).mp
      (inferInstance:MulAction.IsMultiplyPretransitive G (Fin n) 2)
      (x.injective.ne (by decide : (0:Fin 2)≠1))
      (y.injective.ne (by decide : (0:Fin 2)≠1))
    refine ⟨g,Function.Embedding.ext (fun v=> ?_)⟩
    fin_cases v
    · exact hx
    · exact hy
  let u:=cn x y a0
  let v:=cn i j hij
  have inc: {g:G | g.val x=i∧g.val y=j}⊆ {g:G | g•u=v}:=by
    intro g hg
    apply Function.Embedding.ext
    intro a
    fin_cases a
    · exact hg.1
    · exact hg.2
  have c:=@c9 G (Fin 2↪Fin n) _ _ _ _ aa u v
  have c': (Fintype.card (Fin 2↪Fin n):ℝ)*({g:G | g•u=v}.ncard:ℝ)=Fintype.card G:=by
    exact_mod_cast c
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Nat.cast_descFactorial_two] at c'
  apply (le_div_iff₀ denom).mpr
  rw [←c',mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Set.ncard_le_ncard inc) denom.le
theorem cI {n:ℕ} (hn:4≤n) (x y:Fin n):
    ({g:alternatingGroup (Fin n) | g.val x=y}.ncard:ℝ)=
      Fintype.card (alternatingGroup (Fin n))/(n:ℝ):=by
  let :=alternatingGroup.isPretransitive_of_three_le_card (Fin n) (by simpa using (show 3≤n by omega))
  have c:=c9 (G:=alternatingGroup (Fin n)) x y
  rw [Fintype.card_fin] at c
  have a0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  apply (eq_div_iff a0.ne').mpr
  rw [mul_comm]
  exact_mod_cast c
private theorem ch {G X:Type*} [Finite G] [Fintype X] (I J:Set X)
    (F:X→X→Set G) (B:ℝ)
    (bound:∀i∈I,∀j∈J,((F i j).ncard:ℝ)≤B):
    ((⋃i∈I.toFinset,⋃j∈J.toFinset,F i j).ncard:ℝ)≤
      (I.ncard:ℝ)*(J.ncard:ℝ)*B:=by
  have h:=I.toFinset.set_ncard_biUnion_le (fun i=>⋃j∈J.toFinset,F i j)
  have a0:=h.trans (sum_le_sum (fun i _=>J.toFinset.set_ncard_biUnion_le (F i)))
  calc
    _≤ ((∑i∈I.toFinset,∑j∈J.toFinset,(F i j).ncard:ℕ):ℝ):=by exact_mod_cast a0
    _=∑i∈I.toFinset,∑j∈J.toFinset,((F i j).ncard:ℝ):=by simp
    _≤∑i∈I.toFinset,∑_j∈J.toFinset,B:=sum_le_sum fun i hi=>
      sum_le_sum fun j hj=>bound i (by simpa using hi) j (by simpa using hj)
    _=_:=by simp [Set.ncard_eq_toFinset_card',mul_assoc]
private theorem bJ {G:Type*} [Finite G] (A B C:Set G) (h:A⊆B∪C):
    (A.ncard:ℝ)≤ (B.ncard:ℝ)+(C.ncard:ℝ):=by
  exact_mod_cast (Set.ncard_le_ncard h).trans (Set.ncard_union_le B C)
theorem cT {n:ℕ} (hn:4≤n)
    (A:Set (alternatingGroup (Fin n))) (x y:Fin n) (aa:x≠y) (I J:Set (Fin n)):
    ({g∈A | g.val y∈J}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
      ({g∈A | g.val x∉I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))+
      (I.ncard:ℝ)*(J.ncard:ℝ)/((n:ℝ)*(n-1)):=by
  let G:=alternatingGroup (Fin n)
  let D:ℝ:=Fintype.card G
  let O:Set G:={g∈A | g.val x∉I}
  let M:Set G:={g∈A | g.val y∈J}
  let F (i j:Fin n):Set G:={g | g.val x=i∧g.val y=j}
  let U:=⋃i∈I.toFinset,⋃j∈J.toFinset,F i j
  have inc:M⊆O∪U:=by
    intro g hg
    by_cases h:g.val x∈I
    · right
      exact Set.mem_iUnion.mpr ⟨g.val x,Set.mem_iUnion.mpr ⟨by simpa using h,
        Set.mem_iUnion.mpr ⟨g.val y,Set.mem_iUnion.mpr ⟨by simpa using hg.2,rfl,rfl⟩⟩⟩⟩
    · exact Or.inl ⟨hg.1,h⟩
  have cover:=bJ M O U inc
  have a0:=ch I J F (D/((n:ℝ)*(n-1))) (fun i _ j _=>cj hn x y i j aa)
  have hD:0<D:=by dsimp [D];exact_mod_cast Fintype.card_pos (α:=G)
  change (M.ncard:ℝ)/D≤ (O.ncard:ℝ)/D+_
  calc
    _≤ ((O.ncard:ℝ)+ (I.ncard:ℝ)*(J.ncard:ℝ)*(D/((n:ℝ)*(n-1))))/D:=by
      apply div_le_div_of_nonneg_right _ hD.le
      exact cover.trans (add_le_add le_rfl a0)
    _=_:=by rw [add_div];congr 1;field_simp
theorem cU {n:ℕ} (hn:4≤n)
    (A:Set (alternatingGroup (Fin n))) (x y:Fin n) (I J:Set (Fin n)):
    ({g∈A | g.val.symm y∈J}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))≤
      ({g∈A | g.val x∉I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))+
      (I.ncard:ℝ)*(J.ncard:ℝ)/((n:ℝ)*(n-1))+1/(n:ℝ):=by
  let G:=alternatingGroup (Fin n)
  let D:ℝ:=Fintype.card G
  let O:Set G:={g∈A | g.val x∉I}
  let M:Set G:={g∈A | g.val.symm y∈J}
  let V:Set G:={g | g.val x=y}
  let F (i j:Fin n):Set G:={g | x≠j∧g.val x=i∧g.val j=y}
  let U:=⋃i∈I.toFinset,⋃j∈J.toFinset,F i j
  have inc:M⊆ (O∪U)∪V:=by
    intro g hg
    by_cases h:g.val x∈I
    · by_cases a0:x=g.val.symm y
      · exact Or.inr ((congrArg g.val a0).trans (g.val.apply_symm_apply y))
      · left;right
        exact Set.mem_iUnion.mpr ⟨g.val x,Set.mem_iUnion.mpr ⟨by simpa using h,
          Set.mem_iUnion.mpr ⟨g.val.symm y,Set.mem_iUnion.mpr ⟨by simpa using hg.2,
            a0,rfl,g.val.apply_symm_apply y⟩⟩⟩⟩
    · exact Or.inl (Or.inl ⟨hg.1,h⟩)
  have hD:0<D:=by dsimp [D];exact_mod_cast Fintype.card_pos (α:=G)
  have af: (4:ℝ)≤n:=by exact_mod_cast hn
  have ab:=ch I J F (D/((n:ℝ)*(n-1))) (by
    intro i _ j _
    by_cases hj:x=j
    · have emp:F i j= ∅ :=Set.eq_empty_iff_forall_notMem.mpr fun g hg=>hg.1 hj
      rw [emp,Set.ncard_empty,Nat.cast_zero]
      exact div_nonneg hD.le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    · have incl:F i j⊆ {g:G | g.val x=i∧g.val j=y}:=fun _ hg=>hg.2
      exact (show ((F i j).ncard:ℝ)≤_ by exact_mod_cast Set.ncard_le_ncard incl).trans
        (cj hn x j i y hj))
  have cover:=bJ M (O∪U) V inc
  have aa:=bJ (O∪U) O U (fun _ hg=>hg)
  have single: (V.ncard:ℝ)=D/n:=cI hn x y
  change (M.ncard:ℝ)/D≤ (O.ncard:ℝ)/D+_+_
  calc
    _≤ (((O.ncard:ℝ)+ (I.ncard:ℝ)*(J.ncard:ℝ)*(D/((n:ℝ)*(n-1))))+D/n)/D:=by
      apply div_le_div_of_nonneg_right _ hD.le
      exact cover.trans (add_le_add (aa.trans (add_le_add le_rfl ab)) single.le)
    _=_:=by rw [add_div,add_div];congr 1<;>field_simp
end OMA.al
end
section
namespace OMA.al
namespace bC
variable {n:ℕ}
noncomputable def mass (A:Set (alternatingGroup (Fin n))):ℝ:=
  (A.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n))
def position (d:Bool) (g:alternatingGroup (Fin n)) (x:Fin n):Fin n:=
  if d then (g⁻¹).val x else g.val x
def star (d:Bool) (x:Fin n) (I:Set (Fin n)):Set (alternatingGroup (Fin n)):=
  {g | position d g x∈I}
end bC
end OMA.al
end
section
namespace OMA.c2
open Finset
open scoped Classical
noncomputable def measure {Ω:Type*} (N:ℝ) (A:Set Ω):ℝ:=A.ncard/N
private theorem fv {Ω:Type*} [Fintype Ω] (E A:Set Ω):
    (∑x∈E.toFinset,if x∈A then (1:ℝ) else 0)=(E∩A).ncard:=by
  rw [sum_boole,Set.ncard_eq_toFinset_card']
  congr 2
  ext x
  simp
theorem gI {Ω ι:Type*} [Fintype Ω] [Fintype ι]
    (N:ℝ) (hN:0<N) (E:Set Ω) (A:ι→Set Ω) (B:ℝ) (hB:0≤B)
    (aa:∀i j,i≠j→measure N (A i∩A j)≤B):
    (∑i,measure N (E∩A i))^2≤
      measure N E* ((∑i,measure N (E∩A i))+ (Fintype.card ι:ℝ)^2*B):=by
  let v (i:ι) (x:Ω):ℝ:=if x∈A i then 1 else 0
  let w (x:Ω):ℝ:=∑i,v i x
  have first:∑x∈E.toFinset,w x=∑i,((E∩A i).ncard:ℝ):=by
    dsimp [w]
    rw [sum_comm]
    exact sum_congr rfl fun i _=>fv _ _
  have cross (i j:ι): (∑x∈E.toFinset,v i x*v j x)=
      ((E∩ (A i∩A j)).ncard:ℝ):=by
    rw [←fv]
    apply sum_congr rfl
    intro x hx
    by_cases hi:x∈A i<;>by_cases hj:x∈A j<;>simp [v,hi,hj]
  have bound (i j:ι): (∑x∈E.toFinset,v i x*v j x)≤
      (if i=j then ((E∩A i).ncard:ℝ) else 0)+B*N:=by
    rw [cross]
    by_cases h:i=j
    · subst j
      simpa using mul_nonneg hB hN.le
    · simp only [if_neg h,zero_add]
      exact (show ((E∩ (A i∩A j)).ncard:ℝ)≤ (A i∩A j).ncard by
        exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right).trans
        ((div_le_iff₀ hN).mp (aa i j h))
  have second:∑x∈E.toFinset,w x^2≤
      (∑i,((E∩A i).ncard:ℝ))+ (Fintype.card ι:ℝ)^2*(B*N):=calc
    _=∑i,∑j,∑x∈E.toFinset,v i x*v j x:=by
      simp_rw [w,sq,sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _=>sum_comm
    _≤∑i,∑j,((if i=j then ((E∩A i).ncard:ℝ) else 0)+B*N):=
      sum_le_sum fun i _=>sum_le_sum fun j _=>bound i j
    _=_:=by simp [sum_add_distrib,sq,mul_assoc]
  have a0:=(sq_sum_le_card_mul_sum_sq (s:=E.toFinset) (f:=w)).trans
    (mul_le_mul_of_nonneg_left second (Nat.cast_nonneg _))
  rw [first,←Set.ncard_eq_toFinset_card'] at a0
  simp only [measure,←sum_div]
  field_simp [hN.ne']
  nlinarith only [a0]
theorem ik {Ω ι:Type*} [Fintype Ω] [Fintype ι]
    (N:ℝ) (hN:0<N) (E:Set Ω) (A:ι→Set Ω) {δ B:ℝ}
    (af:0<δ) (hB:0≤B) (small:2*B≤δ^2*measure N E)
    (aP:∀i,δ*measure N E≤ measure N (E∩A i))
    (ar:∀i j,i≠j→measure N (A i∩A j)≤B):
    ∑i,measure N (E∩A i)≤ measure N E+2*B/δ^2:=by
  let S:=∑i,measure N (E∩A i)
  let a:=measure N E
  let k:ℝ:=Fintype.card ι
  have hS:0≤S:=sum_nonneg fun _ _=>div_nonneg (Nat.cast_nonneg _) hN.le
  have ha:0≤a:=div_nonneg (Nat.cast_nonneg _) hN.le
  have hk:0≤k:=Nat.cast_nonneg _
  have count:k*(δ*a)≤S:=by simpa [S,a,k] using sum_le_sum (s:=univ) (fun i _=>aP i)
  have aa:S^2≤a*(S+k^2*B):=gI N hN E A B hB ar
  change 2*B≤δ^2*a at small
  change S≤a+2*B/δ^2
  by_cases a0:a=0
  · rw [a0,zero_mul] at aa
    have :S=0:=by nlinarith
    rw [this,a0,zero_add]
    positivity
  have aW:0<a:=lt_of_le_of_ne ha (Ne.symm a0)
  have an: (k*(δ*a))^2≤S^2:=by gcongr
  have aN:=mul_le_mul_of_nonneg_right aa (by positivity :0≤δ^2*a)
  have size:=mul_le_mul_of_nonneg_right an hB
  have ratio:S^2*(δ^2*a-B)≤S*(δ^2*a^2):=by nlinarith only [aN,size]
  by_cases ab:S=0
  · rw [ab];positivity
  have aS:0<S:=lt_of_le_of_ne hS (Ne.symm ab)
  have lin:S*(δ^2*a-B)≤δ^2*a^2:=by
    apply le_of_mul_le_mul_left ?_ aS
    nlinarith only [ratio]
  have pos:0<δ^2*a-B:=by nlinarith [mul_pos (sq_pos_of_pos af) aW]
  apply le_of_mul_le_mul_right ?_ pos
  apply lin.trans
  field_simp [af.ne']
  nlinarith only [mul_nonneg hB (sub_nonneg.mpr small)]
end OMA.c2
end
section
namespace OMA.c2
open Finset OMA.al OMA.al.bC
open scoped Classical
private theorem bB {Ω:Type*} [Fintype Ω] (S:Set Ω):
    (∑x,if x∈S then (1:ℝ) else 0)=S.ncard:=by
  rw [sum_boole,Set.ncard_eq_toFinset_card']
  congr 2
  ext x
  simp
private theorem ft {n:ℕ} (S:Set (alternatingGroup (Fin n))):
    mass ((·⁻¹)⁻¹' S)=mass S:=by
  unfold mass
  rw [Set.ncard_preimage_of_injective_subset_range inv_injective
    (by simp [inv_surjective.range_eq])]
theorem fq {n:ℕ} (hn:4≤n) (d:Bool) (x:Fin n) (I:Set (Fin n)):
    mass (star d x I)=(I.ncard:ℝ)/n:=by
  have fwd:mass (star false x I)=(I.ncard:ℝ)/n:=by
    have row (g:alternatingGroup (Fin n)):
        (∑j∈I.toFinset,if g.val x=j then (1:ℝ) else 0)=
        if g∈star false x I then 1 else 0:=by simp [bC.star,position]
    have count: ((star false x I).ncard:ℝ)=
        (I.ncard:ℝ)* (Fintype.card (alternatingGroup (Fin n))/ (n:ℝ)):=calc
      _=∑g:alternatingGroup (Fin n),∑j∈I.toFinset,if g.val x=j then (1:ℝ) else 0:=by
        rw [←bB];simp_rw [row]
      _=∑j∈I.toFinset,∑g:alternatingGroup (Fin n),if g.val x=j then (1:ℝ) else 0:=sum_comm
      _=∑_j∈I.toFinset,(Fintype.card (alternatingGroup (Fin n))/ (n:ℝ)):=by
        apply sum_congr rfl
        intro j hj
        calc
          _=∑g:alternatingGroup (Fin n),@ite ℝ (g∈ {h:alternatingGroup (Fin n) | h.val x=j})
              (Classical.propDecidable _) 1 0:=by
            apply sum_congr rfl
            intro g hg
            by_cases h:g.val x=j<;>simp [h]
          _=_:=(bB {g:alternatingGroup (Fin n) | g.val x=j}).trans (cI hn x j)
      _=_:=by simp [Set.ncard_eq_toFinset_card']
    unfold mass;rw [count]
    have hG: (Fintype.card (alternatingGroup (Fin n)):ℝ)≠0:=by positivity
    change _/ (Fintype.card (alternatingGroup (Fin n)):ℝ)=_
    field_simp
  cases d
  · exact fwd
  · exact (ft (star false x I)).trans fwd
private theorem eW {n:ℕ} (hn:4≤n) (x y:Fin n) (I J:Set (Fin n))
    (a0:x≠y):
    mass (star false x I∩star false y J)≤ (I.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1)):=by
  have h:=cT hn (star false x I) x y a0 I J
  have empty: {g∈star false x I | g.val x∉I}= ∅ :=by ext g;simp [bC.star,position]
  rw [empty,Set.ncard_empty,Nat.cast_zero,zero_div,zero_add] at h
  exact h
private theorem f3 {n:ℕ} (hn:4≤n) (x y:Fin n) (I J:Set (Fin n)):
    mass (star false x I∩star true y J)≤ (I.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1))+1/n:=by
  have h:=cU hn (star false x I) x y I J
  have empty: {g∈star false x I | g.val x∉I}= ∅ :=by ext g;simp [bC.star,position]
  rw [empty,Set.ncard_empty,Nat.cast_zero,zero_div,zero_add] at h
  exact h
theorem i5 {n:ℕ} (hn:4≤n) (d e:Bool) (x y:Fin n)
    (I J:Set (Fin n)) (distinct:d=e→x≠y):
    mass (star d x I∩star e y J)≤ (I.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1))+1/n:=by
  cases d<;>cases e
  · exact (eW hn x y I J (distinct rfl)).trans (le_add_of_nonneg_right (by positivity))
  · exact f3 hn x y I J
  · rw [Set.inter_comm,mul_comm (I.ncard:ℝ)]
    exact f3 hn y x J I
  · exact (ft (star false x I∩star false y J)).le.trans
      ((eW hn x y I J (distinct rfl)).trans (le_add_of_nonneg_right (by positivity)))
end OMA.c2
end
section
namespace OMA.c2
open Finset OMA.al.bC
open scoped Classical
theorem gz {ι:Type*} [Fintype ι] {n:ℕ} (hn:5≤n)
    (E:Set (alternatingGroup (Fin n))) (d:ι→Bool) (x:ι→Fin n)
    (I:ι→Set (Fin n)) (af:Function.Injective (fun i=> (d i,x i)))
    {δ ε:ℝ} (hd:0<δ) (he:0<ε)
    (ar:∀i,δ*mass E≤ mass (E∩star (d i) (x i) (I i)))
    (dense:∀i,ε/2*mass (star (d i) (x i) (I i))≤ mass (E∩star (d i) (x i) (I i)))
    (lo:100/ (δ^2*n)≤ mass E) (hi:mass E≤δ^2*ε^2/100):
    ∑i,mass (E∩star (d i) (x i) (I i))≤
      mass E+10*(mass E)^2/(δ^2*ε^2)+2/(δ^2*n):=by
  let a:=mass E
  let N:ℝ:=Fintype.card (alternatingGroup (Fin n))
  let B:=5*a^2/ε^2+1/n
  have hN:0<N:=by dsimp [N];positivity
  have aP: (5:ℝ)≤n:=by exact_mod_cast hn
  have aa: (0:ℝ)<n:=by linarith
  have ha:0≤a:=by dsimp [a,mass];positivity
  have size (i:ι): ((I i).ncard:ℝ)/n≤2*a/ε:=by
    have ab:=dense i
    rw [fq (by omega)] at ab
    have sub:mass (E∩star (d i) (x i) (I i))≤a:=
      div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left) hN.le
    apply (le_div_iff₀ he).mpr
    linarith only [ab.trans sub]
  have ratio: (n:ℝ)/(n-1)≤5/4:=(div_le_iff₀ (by linarith)).mpr (by linarith)
  have an (i j:ι) (aN:i≠j):
      mass (star (d i) (x i) (I i)∩star (d j) (x j) (I j))≤B:=by
    have distinct (h:d i=d j) (hh:x i=x j):False:=
      aN (af (Prod.ext h hh))
    apply (i5 (by omega) _ _ _ _ _ _ distinct).trans
    change _≤5*a^2/ε^2+1/n
    refine add_le_add ?_ le_rfl
    calc
      _=((n:ℝ)/(n-1))* (((I i).ncard:ℝ)/n)* (((I j).ncard:ℝ)/n):=by
        field_simp
      _≤ (5/4)* (2*a/ε)* (2*a/ε):=by
        exact mul_le_mul (mul_le_mul ratio (size i) (by positivity) (by norm_num))
          (size j) (by positivity) (by positivity)
      _=_:=by ring
  have hB:0≤B:=by dsimp [B];positivity
  have l:=(div_le_iff₀ (mul_pos (sq_pos_of_pos hd) aa)).mp lo
  change 100≤a*(δ^2*n) at l
  change a≤δ^2*ε^2/100 at hi
  have upper:10*a^2/ε^2≤δ^2*a/2:=by
    apply (div_le_iff₀ (sq_pos_of_pos he)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hi ha]
  have lower:2/(n:ℝ)≤δ^2*a/2:=by
    apply (div_le_iff₀ aa).mpr
    nlinarith only [l]
  have small:2*B≤δ^2*a:=calc
    _=10*a^2/ε^2+2/n:=by dsimp [B];ring
    _≤δ^2*a/2+δ^2*a/2:=add_le_add upper lower
    _=_:=by ring
  have a0:=ik N hN E (fun i=>star (d i) (x i) (I i)) hd hB small ar an
  change _≤a+2*B/δ^2 at a0
  apply a0.trans_eq
  dsimp [B,a]
  ring
theorem i1 {ι:Type*} [Fintype ι] {n:ℕ} (hn:5≤n)
    (E:Set (alternatingGroup (Fin n))) (d:ι→Bool) (x:ι→Fin n)
    (I:ι→Set (Fin n)) (a0:Function.Injective (fun i=> (d i,x i)))
    {δ ε:ℝ} (hd:0<δ) (ar:δ≤1) (he:0<ε)
    (an:∀i,δ*mass E≤ mass (E∩star (d i) (x i) (I i)))
    (dense:∀i,ε/2*mass (star (d i) (x i) (I i))≤ mass (E∩star (d i) (x i) (I i)))
    (lo:100≤δ^3*n*mass E) (hi:100*mass E≤δ^3*ε^2)
    (w:ι→ℝ) (dom:∀i,w i≤ mass (E∩star (d i) (x i) (I i))):
    ∑i,w i≤ (1+δ)*mass E:=by
  let a:=mass E
  have ha:0≤a:=by dsimp [a,mass];positivity
  have af: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  change 100≤δ^3*n*a at lo
  change 100*a≤δ^3*ε^2 at hi
  have dec:δ^3≤δ^2:=by nlinarith only [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr ar)]
  have lower:100/(δ^2*n)≤a:=(div_le_iff₀ (by positivity)).mpr (by
    nlinarith only [lo,mul_le_mul_of_nonneg_right dec (mul_nonneg af.le ha)])
  have upper:a≤δ^2*ε^2/100:=by
    linarith only [hi,mul_le_mul_of_nonneg_right dec (sq_nonneg ε)]
  have aa:10*a^2/(δ^2*ε^2)≤δ*a/2:=by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hi ha,sq_nonneg a]
  have ab:2/(δ^2*n)≤δ*a/2:=by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [lo]
  have total:=gz hn E d x I a0 hd he an dense lower upper
  apply (sum_le_sum (s:=univ) fun i _=>dom i).trans (total.trans ?_)
  change a+10*a^2/(δ^2*ε^2)+2/(δ^2*n)≤ (1+δ)*a
  linarith only [aa,ab]
end OMA.c2
end
section
open Finset OMA.ax OMA.c2 OMA.al.bC
open scoped Classical
namespace OMA.ai
private theorem jK {n:ℕ} (hn:2≤n) (A:Set (alternatingGroup (Fin n))):
    mass A=2*a1 A:=by
  haveI:Nontrivial (Fin n):=Fin.nontrivial_iff_two_le.mpr hn
  have hc:2*Fintype.card (alternatingGroup (Fin n))=n.factorial:=by
    simpa only [←Nat.card_eq_fintype_card,Nat.card_perm,Nat.card_fin] using
      two_mul_nat_card_alternatingGroup (α:=Fin n)
  have a0: (2:ℝ)*Fintype.card (alternatingGroup (Fin n))=n.factorial:=by exact_mod_cast hc
  unfold mass a1
  rw [←a0]
  ring
theorem ed {n:ℕ} (hn:5≤n) (A:Set (alternatingGroup (Fin n)))
    {δ t s:ℝ} (hd:0<δ) (aW:δ≤1) (ht:0<t)
    (hs:δ*(n*a1 A)≤ s)
    (aN:50≤δ^3*n*a1 A) (ar:50*a1 A≤δ^3*t^2):
    ∑i,(a5 A t s false i+a5 A t s true i)≤
      (1+δ)*((n:ℝ)*a1 A):=by
  classical
  let a:=a1 A
  let K:={q:Bool×Fin n//s<av A t q.1 q.2}
  let b (q:K):=q.1.1
  let x (q:K):=q.1.2
  let J (q:K):=b1 A t (b q) (x q)
  let S (q:K):=star (b q) (x q) ((J q:Finset _):Set (Fin n))
  let row (q:K):=av A t (b q) (x q)
  let w (q:K):=2*row q/ ((n:ℝ)-1)
  have ha:0≤a:=by dsimp [a,a1];positivity
  have ba: (5:ℝ)≤n:=by exact_mod_cast hn
  have ab: (0:ℝ)<n:=by linarith
  have a0: (0:ℝ)<n-1:=by linarith
  have norm (U:Set (alternatingGroup (Fin n))):=jK (by omega :2≤n) U
  have star_eq (q:K): {g∈A | aA (b q) (x q) g∈J q}=A∩S q:=by
    ext g
    cases word:b q<;>simp [S,aA,OMA.al.bC.star,position,word]
  have dom (q:K):w q≤ mass (A∩S q):=by
    dsimp only [w,row]
    rw [norm,c7,cy (by omega),star_eq]
    apply (div_le_iff₀ a0).mpr
    have :0≤ ((J q).card:ℝ)/n*a:=by positivity
    change 2*(((n:ℝ)-1)*(a1 (A∩S q)- ((J q).card:ℝ)/n*a))≤_
    nlinarith only [mul_nonneg a0.le this]
  have aS (q:K):δ*mass A≤ mass (A∩S q):=by
    apply le_trans _ (dom q)
    rw [norm]
    apply (le_div_iff₀ a0).mpr
    have hq:s<row q:=q.2
    change δ*((n:ℝ)*a)≤ s at hs
    change δ*(2*a)*((n:ℝ)-1)≤2*row q
    nlinarith only [hs,hq,mul_nonneg hd.le ha]
  have dense (q:K): (2*t)/2*mass (S q)≤ mass (A∩S q):=by
    apply le_trans _ (dom q)
    have threshold: (J q).card*t≤row q:=by
      change _≤av A t (b q) (x q)
      rw [c7]
      exact (by simpa [J] using (sum_le_sum (s:=J q) (f:=fun _=>t)
        (g:=fun j=>b0 A (aA (b q) (x q)) j)
        fun j hj=> (mem_filter.mp hj).2))
    rw [show mass (S q)=(↑(J q).card:ℝ)/n by
      simpa only [S,Set.ncard_coe_finset] using fq (by omega) (b q) (x q) (↑(J q))]
    apply (le_div_iff₀ a0).mpr
    apply (le_of_mul_le_mul_right ?_ ab)
    have af:0≤ (J q).card*t:=mul_nonneg (Nat.cast_nonneg _) ht.le
    have aa:=mul_le_mul_of_nonneg_right threshold ab.le
    field_simp
    nlinarith only [aa,af,mul_nonneg af ab.le]
  have aP:Function.Injective (fun q:K=> (b q,x q)):=fun _ _ h=>Subtype.ext h
  have lo:100≤δ^3*n*mass A:=by rw [norm];linarith only [aN]
  have hi:100*mass A≤δ^3*(2*t)^2:=by rw [norm];nlinarith only [ar]
  have pack:=i1 hn A b x (fun q=> (↑(J q):Set (Fin n))) aP
    hd aW (mul_pos (by norm_num) ht) aS dense lo hi w dom
  have an: (∑q:K,row q)=∑i,(a5 A t s false i+a5 A t s true i):=by
    change (∑q: {q:Bool×Fin n//s<av A t q.1 q.2},
      av A t q.val.1 q.val.2)=_
    rw [←sum_toFinset_eq_subtype (fun q:Bool×Fin n=>s<av A t q.1 q.2)
      (fun q=>av A t q.1 q.2),Set.toFinset_ofPred,sum_filter,Fintype.sum_prod_type]
    simp only [a5,Fintype.sum_bool,sum_add_distrib]
    ring
  rw [norm] at pack
  have aa:2*(∑q:K,row q)/ ((n:ℝ)-1)≤ (1+δ)*(2*a):=by
    simpa only [w,←sum_div,←mul_sum] using pack
  rw [←an]
  nlinarith only [(div_le_iff₀ a0).mp aa,mul_nonneg (by linarith :0≤1+δ) ha]
end OMA.ai
end
section
open Filter Finset Green4 OMA.ax
namespace OMA.ai
def cu {n:ℕ} (A:Set (alternatingGroup (Fin n))) (t s d:ℝ):Prop:=
  0<d∧d≤1∧0<t∧d*((n:ℝ)*a1 A)≤ s∧
    50≤d^3*n*a1 A∧50*a1 A≤d^3*t^2
theorem er {n:ℕ} (hn:5≤n) (A:Set (alternatingGroup (Fin n)))
    {t s d:ℝ} (h:cu A t s d):cq A t s:=by
  obtain ⟨hd,a0,ht,hs,ab,aa⟩:=h
  apply (ed hn A hd a0 ht hs ab aa).trans
  apply mul_le_mul_of_nonneg_right (by linarith only [a0])
  unfold a1
  positivity
def dn (n:ℕ) (δ:ℝ):Prop:=
  ∀A:Set (alternatingGroup (Fin n)),ProdFree A→ (n:ℝ)^(-(2:ℝ)/3)/δ^2≤a8 A→
    ∃t s ε d:ℝ,cu A t s d∧0≤ε∧ε≤1∧2*ε+3*d+4/n≤1/200∧
      (n:ℝ)*δ*a8 A*a8 A≤2*t∧
      (1-ε)*(((n:ℝ)-1)*a1 A)^2≤∑i,
        (a5 A t s false i^2+a5 A t s true i^2+
          a5 A t s false i*a5 A t s true i)
def dh (n:ℕ) (δ:ℝ):Prop:=
  ∀A:Set (alternatingGroup (Fin n)),ProdFree A→ (n:ℝ)^(-(2:ℝ)/3)/δ^2≤a8 A→
    ∀C⊆A,(n:ℝ)^(-(2:ℝ)/3)/δ^2<a8 C→
      ∃ta sa da tc sc dc:ℝ,cu A ta sa da∧cu C tc sc dc∧
        (n:ℝ)*δ*a8 A*a8 C≤2*ta∧ (n:ℝ)*δ*a8 A*a8 C≤2*tc∧
        c3 A C ta sa tc sc
theorem gX {n:ℕ} (hn:5≤n) {δ:ℝ} (h:dn n δ):
    dE n δ:=by
  intro A pf ha
  obtain ⟨t,s,ε,d,⟨hd,ab,ht,hs,aa,a0⟩,he,af,small,k,ol⟩:=h A pf ha
  exact ⟨t,s,ε,d,ht.le,he,af,hd.le,small,k,ed hn A hd ab ht hs aa a0,ol⟩
theorem gK {n:ℕ} (hn:5≤n) {δ:ℝ} (h:dh n δ):
    dx n δ:=by
  intro A pf ha C sub hc
  obtain ⟨ta,sa,da,tc,sc,dc,pa,pc,ka,kc,ol⟩:=h A pf ha C sub hc
  exact ⟨ta,sa,tc,sc,pa.2.2.1.le,pc.2.2.1.le,ka,kc,
    er hn A pa,er hn C pc,ol⟩
theorem fL
    (self:∃k:ℕ,∀ᶠ n:ℕ in atTop,dn n (1/(100*Real.log n^k)))
    (a0:∃k:ℕ,∀ᶠ n:ℕ in atTop,dh n (1/(100*Real.log n^k))):
    OMA.aY.H1:=by
  obtain ⟨k,hk⟩:=self
  obtain ⟨l,hl⟩:=a0
  apply g5
  · exact ⟨k,(hk.and (eventually_ge_atTop 5)).mono fun _ h=>gX h.2 h.1⟩
  · exact ⟨l,(hl.and (eventually_ge_atTop 5)).mono fun _ h=>gK h.2 h.1⟩
end OMA.ai
end
section
open Filter Asymptotics
namespace OMA.ai
def bf (N d a b c:ℝ):Prop:=
  0<a∧50≤d^3*N*a∧50*a≤d^3*(N*d*a*min b c)^2∧
    a≤N*d*a*min b c∧Real.log (1/a)≤Real.log N
theorem g9 {N d r:ℝ} (hN:0<N) (hd:0<d) (a0:d≤1)
    (af:50*d≤8) (hr:0<r) (ab:50≤d^3*N*r)
    (aa:N^2*d^6*r^3=8) {a b c:ℝ} (ha:r≤a) (hb:r≤b) (hc:r≤c):
    bf N d a b c∧bf N d b c a∧bf N d c a b∧
      1≤N^2*d^4*a*b*c:=by
  have loc:50≤N^2*d^5*r^3:=by
    apply le_of_mul_le_mul_left ?_ hd
    nlinarith only [af,aa]
  have row {a b c:ℝ} (ha:r≤a) (hb:r≤b) (hc:r≤c):bf N d a b c:=by
    have hn:0<a:=hr.trans_le ha
    have aN:=le_min hb hc
    have an:d^3≤d:=by
      simpa only [pow_one] using (pow_le_pow_of_le_one hd.le a0 (by decide :1≤3))
    have size:1≤N*d*r:=by
      nlinarith only [ab,mul_le_mul_of_nonneg_right an (mul_nonneg hN.le hr.le)]
    have ar:1≤N*r:=by
      nlinarith only [size,mul_le_mul_of_nonneg_right a0 (mul_nonneg hN.le hr.le)]
    have scale:50≤N^2*d^5*(a*(min b c)^2):=calc
      _≤N^2*d^5*r^3:=loc
      _=(N^2*d^5)*(r*r^2):=by ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul ha (by gcongr) (sq_nonneg _) hn.le
    refine ⟨hn,ab.trans (mul_le_mul_of_nonneg_left ha (by positivity)), ?_, ?_, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right scale hn.le]
    · have h:=size.trans (mul_le_mul_of_nonneg_left aN (mul_nonneg hN.le hd.le))
      nlinarith only [mul_le_mul_of_nonneg_right h hn.le]
    · apply Real.log_le_log (by positivity)
      apply (div_le_iff₀ hn).mpr
      nlinarith only [ar,mul_le_mul_of_nonneg_left ha hN.le]
  refine ⟨row ha hb hc,row hb hc ha,row hc ha hb,?_⟩
  have power:d^6≤d^4:=pow_le_pow_of_le_one hd.le a0 (by decide)
  have prod:r*r*r≤a*b*c:=
    mul_le_mul (mul_le_mul ha hb hr.le (hr.trans_le ha).le) hc hr.le
      (mul_nonneg (hr.trans_le ha).le (hr.trans_le hb).le)
  have bound:N^2*d^6*(r*r*r)≤N^2*d^4*(a*b*c):=
    mul_le_mul (mul_le_mul_of_nonneg_left power (sq_nonneg N)) prod (by positivity) (by positivity)
  nlinarith only [aa,bound]
theorem gq:∀ᶠ n:ℕ in atTop,
    let N:ℝ:=n
    let q:=1/(100*Real.log N^6)
    let d:=2*q
    let r:=N^(-(2:ℝ)/3)/(2*q^2)
    0<q∧q≤1/100∧0<r∧∀a b c:ℝ,r≤a→ r≤b→ r≤c→
      bf N d a b c∧bf N d b c a∧bf N d c a b∧
        1≤N^2*d^4*a*b*c:=by
  have a0:∀ᶠ n:ℕ in atTop,1≤Real.log n:=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)
  have ab: (fun x:ℝ=>1250*Real.log x^6)=o[atTop] (fun x:ℝ=>x^(1/3:ℝ)):=by
    simpa only [Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num :0< (1/3:ℝ))).const_mul_left (1250:ℝ)
  have af:∀ᶠ x:ℝ in atTop,0< ‖x^(1/3:ℝ)‖ :=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact norm_pos_iff.mpr (Real.rpow_pos_of_pos hx _).ne'
  have aa:=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (ab.eventuallyLT_norm_of_eventually_pos af)
  filter_upwards [a0,aa,eventually_ge_atTop (1:ℕ)] with n hL hB hn
  dsimp only
  let N:ℝ:=n
  let q:=1/(100*Real.log N^6)
  let r:=N^(-(2:ℝ)/3)/(2*q^2)
  have hN:0<N:=by dsimp [N];exact_mod_cast (show 0<n by omega)
  change 1≤Real.log N at hL
  have aN:0<Real.log N:=by linarith
  have aP:=one_le_pow₀ hL (n:=6)
  have positive:=Real.rpow_pos_of_pos hN (1/3:ℝ)
  change ‖1250*Real.log N^6‖ < ‖N^(1/3:ℝ)‖ at hB
  have an:1250*Real.log N^6<N^(1/3:ℝ):=by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity :0≤1250*Real.log N^6),
      abs_of_nonneg positive.le] using hB
  have hq:0<q:=by dsimp [q];positivity
  have ar:q≤1/100:=by
    dsimp [q]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hr:0<r:=div_pos (Real.rpow_pos_of_pos hN _) (by positivity)
  refine ⟨hq,ar,hr,?_⟩
  intro a b c ha hb hc
  apply g9 (r:=r) hN (by positivity) (by linarith) (by linarith) hr _ _ ha hb hc
  · have shift:N*N^(-(2:ℝ)/3)=N^(1/3:ℝ):=by
      nth_rw 1 [←Real.rpow_one N]
      rw [←Real.rpow_add hN]
      norm_num
    have eq: (2*q)^3*N*r=4*N^(1/3:ℝ)/(100*Real.log N^6):=calc
      _=4*q*(N*N^(-(2:ℝ)/3)):=by dsimp [r];field_simp;ring
      _=_:=by rw [shift];dsimp [q];ring
    rw [eq]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [an]
  · have core:N^2*(N^(-(2:ℝ)/3))^3=1:=by
      rw [←Real.rpow_natCast N 2,←Real.rpow_natCast _ 3,←Real.rpow_mul hN.le,←Real.rpow_add hN]
      norm_num
    calc
      _=8*(N^2*(N^(-(2:ℝ)/3))^3):=by dsimp [r];field_simp;ring
      _=_:=by rw [core];ring
end OMA.ai
end
section
open Finset OMA.bH OMA.bm OMA.ax
open scoped Matrix.Norms.Frobenius
namespace OMA.ai
variable {I J K:Type*} [Fintype I] [Fintype J] [Fintype K]
noncomputable def ay (A:Matrix I J ℝ) (ε:ℝ):Matrix I J ℝ:=
  fun i j=>if ε≤A i j then A i j else 0
noncomputable def aJ (A:Matrix I J ℝ) (ε:ℝ):Matrix I J ℝ:=
  aC A-ay A ε
noncomputable def aK (A:Matrix I J ℝ) (i:I):ℝ:=∑j,A i j
noncomputable def bl (A:Matrix I J ℝ) (j:J):ℝ:=∑i,A i j
theorem dt (B B':Matrix I K ℝ) (A A':Matrix K J ℝ)
    (D D':Matrix I J ℝ)
    (hB:∀i k,0≤B i k) (lB:∀i k,B i k≤B' i k)
    (hA:∀k j,0≤A k j) (lA:∀k j,A k j≤A' k j)
    (hD:∀i j,0≤D i j) (lD:∀i j,D i j≤D' i j):
    contraction B A D≤contraction B' A' D':=by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul (mul_le_mul (lB i k) (lA k j) (hA k j) ((hB i k).trans (lB i k)))
    (lD i j) (hD i j) (mul_nonneg ((hB i k).trans (lB i k)) ((hA k j).trans (lA k j)))
theorem gP (b:ℝ) (A:Matrix K J ℝ) (D:Matrix I J ℝ):
    contraction (fun _ _=>b) A D=b*∑j,bl A j*bl D j:=by
  unfold contraction bl
  rw [Finset.sum_comm (s:=(Finset.univ:Finset I)) (t:=(Finset.univ:Finset J))]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem gn (B:Matrix I K ℝ) (a:ℝ) (D:Matrix I J ℝ):
    contraction B (fun _ _=>a) D=a*∑i,aK B i*aK D i:=by
  simp only [contraction,aK,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem gC (B:Matrix I K ℝ) (A:Matrix K J ℝ) (d:ℝ):
    contraction B A (fun _ _=>d)=d*∑k,bl B k*aK A k:=by
  unfold contraction bl aK
  change (∑i,∑j,∑k,B i k*A k j*d)=_
  conv_lhs=>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s:=(Finset.univ:Finset I)) (t:=(Finset.univ:Finset K))]
  conv_lhs=>
    enter [2,k]
    rw [Finset.sum_comm]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring
omit [Fintype I] [Fintype J] in
theorem bY (A:Matrix I J ℝ) {ε:ℝ} (hε:0≤ε) (i:I) (j:J):
    0≤ay A ε i j:=by
  unfold ay
  split_ifs with h
  · exact hε.trans h
  · rfl
noncomputable def bO (B:Matrix I K ℝ) (A:Matrix K J ℝ)
    (D:Matrix I J ℝ) (b a d:ℝ):ℝ:=
    ‖a7 B‖ * ‖aJ A a‖ * ‖aC D‖ +
    ‖a7 B‖ * ‖ay A a‖ * ‖aJ D d‖ +
    ‖aJ B b‖ * ‖a7 A‖ * ‖aC D‖ +
    ‖ay B b‖ * ‖a7 A‖ * ‖aJ D d‖ +
    ‖aJ B b‖ * ‖aC A‖ * ‖a7 D‖ +
    ‖ay B b‖ * ‖aJ A a‖ * ‖a7 D‖ +
    ‖a7 B‖ * ‖a7 A‖ * ‖a7 D‖
theorem hO (B:Matrix I K ℝ) (A:Matrix K J ℝ) (D:Matrix I J ℝ)
    {b a d β α γ:ℝ} (hb:0≤b) (ha:0≤a) (hd:0≤d)
    (aN:∀i k,a7 B i k≤β)
    (ar:∀k j,a7 A k j≤α)
    (aP:∀i j,a7 D i j≤γ):
    -(β*(∑j,bl (ay A a) j*bl (ay D d) j)+
      α*(∑i,aK (ay B b) i*aK (ay D d) i)+
      γ*(∑k,bl (ay B b) k*aK (ay A a) k)+
      bO B A D b a d)≤contraction B A D:=by
  have left :=dt (a7 B) (fun _ _=>β)
    (ay A a) _ (ay D d) _ (fun _ _=>le_max_right _ _) aN
    (bY A ha) (fun _ _=>le_rfl) (bY D hd) (fun _ _=>le_rfl)
  have middle:=dt (ay B b) _ (a7 A) (fun _ _=>α)
    (ay D d) _ (bY B hb) (fun _ _=>le_rfl)
    (fun _ _=>le_max_right _ _) ar (bY D hd) (fun _ _=>le_rfl)
  have right :=dt (ay B b) _ (ay A a) _ (a7 D)
    (fun _ _=>γ) (bY B hb) (fun _ _=>le_rfl) (bY A ha)
    (fun _ _=>le_rfl) (fun _ _=>le_max_right _ _) aP
  rw [gP] at left
  rw [gn] at middle
  rw [gC] at right
  have a0:=(abs_le.mp (b8 (a7 B) (aJ A a) (aC D))).2
  have aa:=(abs_le.mp (b8 (a7 B) (ay A a) (aJ D d))).2
  have ab:=(abs_le.mp (b8 (aJ B b) (a7 A) (aC D))).2
  have af:=(abs_le.mp (b8 (ay B b) (a7 A) (aJ D d))).2
  have an:=(abs_le.mp (b8 (aJ B b) (aC A) (a7 D))).2
  have e₆:=(abs_le.mp (b8 (ay B b) (aJ A a) (a7 D))).2
  have e₇:=(abs_le.mp (b8 (a7 B) (a7 A) (a7 D))).2
  simp only [aJ,d7,cZ,d3] at a0 aa ab af an e₆
  have aS:contraction B A D=
      contraction (aC B-a7 B) (aC A-a7 A)
        (aC D-a7 D):=by simp only [cA]
  rw [aS]
  simp only [d7,cZ,d3,bO,aJ]
  linarith only [left,middle,right,a0,aa,ab,af,an,e₆,e₇,
    bx (aC B) (aC A) (aC D)
      (fun _ _=>le_max_right _ _) (fun _ _=>le_max_right _ _) (fun _ _=>le_max_right _ _),
    bx (a7 B) (a7 A) (aC D)
      (fun _ _=>le_max_right _ _) (fun _ _=>le_max_right _ _) (fun _ _=>le_max_right _ _),
    bx (a7 B) (aC A) (a7 D)
      (fun _ _=>le_max_right _ _) (fun _ _=>le_max_right _ _) (fun _ _=>le_max_right _ _),
    bx (aC B) (a7 A) (a7 D)
      (fun _ _=>le_max_right _ _) (fun _ _=>le_max_right _ _) (fun _ _=>le_max_right _ _)]
end OMA.ai
end
section
open Filter Finset OMA.bH OMA.bm
  OMA.ax OMA.aw
open scoped Matrix.Norms.Frobenius
namespace OMA.ai
theorem d4 {m:ℕ} (hm:2≤ m) (A:Set (alternatingGroup (Fin m)))
    (ha:0<a1 A) (i j:Fin m):
    a7 (ao A) i j≤a1 A:=by
  have aa: (2:ℝ)≤ m:=by exact_mod_cast hm
  have a0:0≤ ((m:ℝ)-1)/m:=div_nonneg (by linarith) (by linarith)
  have hs: ((m:ℝ)-1)/m≤1:=(div_le_one (by linarith)).mpr (by linarith)
  have h₁:=mul_le_of_le_one_left ha.le hs
  have h₂:=mul_nonneg (mul_nonneg a0 ha.le) (bz A i j)
  change max (-(ah A i j)) 0≤a1 A
  rw [d5 hm A ha]
  exact max_le (by linarith only [h₁,h₂]) ha.le
theorem gB {m:ℕ} (hm:2≤ m)
    (A B D:Set (alternatingGroup (Fin m))) {a b d:ℝ} (ha:0≤a) (hb:0≤b)
    (hd:0≤d) (hA:0<a1 A) (hB:0<a1 B) (hD:0<a1 D):
    -(a1 B*(∑j,av A a true j*av D d true j)+
      a1 A*(∑i,av B b false i*av D d false i)+
      a1 D*(∑k,av B b true k*av A a false k)+
      bO (ao B) (ao A) (ao D) b a d)
      ≤ ((m:ℝ)-1)^2*aU A B D:=by
  have a0: (2:ℝ)≤ m:=by exact_mod_cast hm
  rw [ef,mul_div_cancel₀ _ (pow_ne_zero 2 (by linarith))]
  have col (T:Set (alternatingGroup (Fin m))) (e:ℝ):
      bl (ay (ao T) e)=av T e true:=by
    funext i
    simp [bl,ay,ao,av]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · exact if_pos h
    · exact if_neg h
  have row (T:Set (alternatingGroup (Fin m))) (e:ℝ):
      aK (ay (ao T) e)=av T e false:=by
    funext i
    simp [aK,ay,ao,av]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · exact if_pos h
    · exact if_neg h
  have h:=hO (ao B) (ao A) (ao D)
    hb ha hd (d4 hm B hB) (d4 hm A hA)
    (d4 hm D hD)
  simpa only [col,row] using h
theorem cb {I J:Type*} [Fintype I] [Fintype J] (X:Matrix I J ℝ):
    ‖X‖^2=∑i,∑j,(X i j)^2:=by
  rw [bK,Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>sq_nonneg _
theorem jv {m:ℕ} (A:Set (alternatingGroup (Fin m))) {ε:ℝ} (hε:0≤ε):
    ‖aJ (ao A) ε‖^2≤fh A ε:=by
  rw [cb]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (max (ah A i j) 0-
    (if ε≤ah A i j then ah A i j else 0))^2≤
    if ah A i j≤ε then (ah A i j)^2 else 0
  by_cases h:ε≤ah A i j
  · rw [if_pos h,max_eq_left (hε.trans h),sub_self]
    split_ifs <;>simp [sq_nonneg]
  · rw [if_neg h,sub_zero,if_pos (le_of_not_ge h)]
    by_cases h':0≤ah A i j
    · simp [max_eq_left h']
    · simp [max_eq_right (le_of_not_ge h'),sq_nonneg]
theorem j1 {I J:Type*} [Fintype I] [Fintype J] (X:Matrix I J ℝ) (ε:ℝ):
    ‖ay X ε‖^2≤ ‖X‖^2:=by
  rw [cb,cb]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (if ε≤X i j then X i j else 0)^2≤ (X i j)^2
  split_ifs <;>simp [sq_nonneg]
theorem ga:∀ᶠ m:ℕ in atTop,
    ∀ (A:Set (alternatingGroup (Fin m))) (ε:ℝ),0<a1 A→a1 A≤ε→
    let X:=ao A
    ‖a7 X‖^2≤4*m*(a1 A)^2*Real.log (1/a1 A)∧
    ‖aJ X ε‖^2≤12*m*a1 A*ε*Real.log (1/a1 A)∧
    ‖ay X ε‖^2≤ m*a1 A∧ ‖aC X‖^2≤ m*a1 A:=by
  filter_upwards [dq,eP,eventually_ge_atTop 2] with m aa trunc hm
  intro A ε ha he
  dsimp only
  have full:=OMA.aR.dV hm A
  change (∑i,∑j,(ao A i j)^2)≤ ((m:ℝ)-1)*a1 A at full
  rw [←cb] at full
  have a0: ‖ao A‖^2≤ m*a1 A:=by linarith only [full,ha]
  refine ⟨?_,(jv A (ha.le.trans he)).trans (trunc A ε ha he).1,
    (j1 _ _).trans a0,?_⟩
  · rw [cb]
    exact e9 hm A ha (aa A ha)
  · apply le_trans _ a0
    exact pow_le_pow_left₀ (norm_nonneg _) (eo _) 2
end OMA.ai
end
section
namespace OMA.ai
theorem c0 {n a b c L δ N R P:ℝ}
    (hn:0≤n) (ha:0≤a) (hb:0≤b) (hc:0≤c) (hL:0≤L) (a0:0≤δ)
    (neg:N^2≤4*n*a^2*L)
    (weak:R^2≤12*n*b*(n*δ*b*min a c)*L) (full:P^2≤n*c):
    N*R*P≤7*n^2*a*b*c*L*Real.sqrt δ:=by
  have hq:=mul_le_mul (mul_le_mul neg weak (sq_nonneg _) (by positivity)) full
    (sq_nonneg _) (by positivity)
  have scale: (4*n*a^2*L)*(12*n*b*(n*δ*b*min a c)*L)*(n*c)≤
      (7*n^2*a*b*c*L*Real.sqrt δ)^2:=by
    simp only [mul_pow,Real.sq_sqrt a0]
    calc
      _=(48*n^4*a^2*b^2*c*L^2*δ)*min a c:=by ring
      _≤ (48*n^4*a^2*b^2*c*L^2*δ)*c:=mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _≤_:=by nlinarith only [show 0≤n^4*a^2*b^2*c^2*L^2*δ by positivity]
  apply le_of_pow_le_pow_left₀ (by decide :2≠0) (by positivity)
  simpa only [mul_pow] using hq.trans scale
theorem il {n a b c L δ X Y Z:ℝ}
    (hn:0≤n) (ha:0≤a) (hb:0≤b) (hc:0≤c) (hL:0≤L) (aa:0≤δ)
    (a0:L≤n*δ) (hx:X^2≤4*n*a^2*L) (hy:Y^2≤4*n*b^2*L)
    (hz:Z^2≤4*n*c^2*L):
    X*Y*Z≤8*n^2*a*b*c*L*Real.sqrt δ:=by
  have hq:=mul_le_mul (mul_le_mul hx hy (sq_nonneg _) (by positivity)) hz
    (sq_nonneg _) (by positivity)
  have scale: (4*n*a^2*L)*(4*n*b^2*L)*(4*n*c^2*L)≤ (8*n^2*a*b*c*L*Real.sqrt δ)^2:=by
    simp only [mul_pow,Real.sq_sqrt aa]
    calc
      _=(64*n^3*a^2*b^2*c^2*L^2)*L:=by ring
      _≤ (64*n^3*a^2*b^2*c^2*L^2)*(n*δ):=mul_le_mul_of_nonneg_left a0 (by positivity)
      _=_:=by ring
  apply le_of_pow_le_pow_left₀ (by decide :2≠0) (by positivity)
  simpa only [mul_pow] using hq.trans scale
end OMA.ai
end
section
open Filter OMA.bH OMA.bm OMA.ax
open scoped Matrix.Norms.Frobenius
namespace OMA.ai
def aF (n δ α β γ:ℝ):ℝ:=n*δ*α*min β γ
theorem gb:∀ᶠ m:ℕ in atTop,
    ∀ (A B D:Set (alternatingGroup (Fin m))) (δ L:ℝ),
    let a:=a1 A
    let b:=a1 B
    let c:=a1 D
    0≤δ→0≤L→L≤ m*δ→
    0<a→0<b→0<c→
    Real.log (1/a)≤L→Real.log (1/b)≤L→Real.log (1/c)≤L→
    a≤aF m δ a b c→b≤aF m δ b a c→c≤aF m δ c a b→
    bO (ao B) (ao A) (ao D)
      (aF m δ b a c) (aF m δ a b c) (aF m δ c a b)≤
      50*(m:ℝ)^2*a*b*c*L*Real.sqrt δ:=by
  filter_upwards [ga] with m ca
  intro A B D δ L a b c a0 hL cf ha hb hc la lb lc ea eb ec
  let eA:=aF m δ a b c
  let eB:=aF m δ b a c
  let eD:=aF m δ c a b
  let MA:=ao A
  let MB:=ao B
  let MD:=ao D
  have bound (T:Set (alternatingGroup (Fin m))) (ε:ℝ)
      (hT:0<a1 T) (aa:a1 T≤ε) (bc:Real.log (1/a1 T)≤L):
      let M:=ao T
      ‖a7 M‖^2≤4*m*(a1 T)^2*L∧
      ‖aJ M ε‖^2≤12*m*a1 T*ε*L∧
      ‖ay M ε‖^2≤ m*a1 T∧ ‖aC M‖^2≤ m*a1 T:=by
    obtain ⟨hn,hr,hs,hp⟩:=ca T ε hT aa
    have hε:=hT.le.trans aa
    exact ⟨hn.trans (mul_le_mul_of_nonneg_left bc (by positivity)),
      hr.trans (mul_le_mul_of_nonneg_left bc (by positivity)),hs,hp⟩
  obtain ⟨aN,aW,aS,aP⟩:=bound A eA ha ea la
  obtain ⟨bN,bW,bS,bP⟩:=bound B eB hb eb lb
  obtain ⟨dN,dW,dS,dP⟩:=bound D eD hc ec lc
  have hn:0≤ (m:ℝ):=Nat.cast_nonneg _
  have ab:=c0 hn hb.le ha.le hc.le hL a0 bN aW dP
  have af:=c0 hn hb.le hc.le ha.le hL a0 bN
    (by simpa only [eD,aF,min_comm b a] using dW:
       ‖aJ MD eD‖^2≤12*(m:ℝ)*c*(m*δ*c*min b a)*L) aS
  have an:=c0 hn ha.le hb.le hc.le hL a0 aN bW dP
  have ar:=c0 hn ha.le hc.le hb.le hL a0 aN dW bS
  have ba:=c0 hn hc.le hb.le ha.le hL a0 dN
    (by simpa only [eB,aF,min_comm c a] using bW:
       ‖aJ MB eB‖^2≤12*(m:ℝ)*b*(m*δ*b*min c a)*L) aP
  have e₆:=c0 hn hc.le ha.le hb.le hL a0 dN
    (by simpa only [eA,aF,min_comm c b] using aW:
       ‖aJ MA eA‖^2≤12*(m:ℝ)*a*(m*δ*a*min c b)*L) bS
  have e₇:=il hn hb.le ha.le hc.le hL a0 cf bN aN dN
  change bO MB MA MD eB eA eD≤_
  unfold bO
  dsimp only [MA,MB,MD,a,b,c] at ab af an ar ba e₆ e₇⊢
  linarith only [ab,af,an,ar,ba,e₆,e₇]
end OMA.ai
end
section
open Finset OMA.ax
namespace OMA.ai
theorem jb {m:ℕ} (A B D:Set (alternatingGroup (Fin m)))
    (h:∀a∈A,∀b∈B,a*b∉D):b9 A B D=0:=by
  have empty: {p:alternatingGroup (Fin m)×alternatingGroup (Fin m) |
      p.1∈A∧p.2∈B∧p.1*p.2∈D}= ∅ :=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ ⟨ha,hb,hd⟩
    exact h a ha b hb hd
  simp [b9,empty]
theorem gZ {n q δ:ℝ} (hn:0<n) (hq:0≤q)
    (h:1≤n^2*δ^4*q):2/n*Real.sqrt q≤2*δ^2*q:=by
  have hs:=Real.sq_sqrt hq
  have lo:1≤n*δ^2*Real.sqrt q:=by
    apply le_of_pow_le_pow_left₀ (by decide :2≠0) (by positivity)
    simpa only [one_pow,mul_pow,←pow_mul,hs,show 2*2=4 by decide] using h
  have hh:=mul_le_mul_of_nonneg_right lo (Real.sqrt_nonneg q)
  rw [one_mul,mul_assoc,←sq,hs] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hn]
  linarith only [hh]
theorem gw {m:ℕ} (hm:10≤ m)
    (A B D:Set (alternatingGroup (Fin m))) (δ:ℝ)
    (h:∀a∈A,∀b∈B,a*b∉D)
    (hd:1≤ (m:ℝ)^2*δ^4*(a1 A*a1 B*a1 D)):
    ((m:ℝ)-1)^2*(a1 A*a1 B*a1 D)*(1-2*δ^2)≤
      -(((m:ℝ)-1)^2*aU A B D):=by
  let q:=a1 A*a1 B*a1 D
  have hq:0≤q:=by unfold q a1;positivity
  have a0:0< (m:ℝ):=by exact_mod_cast (show 0< m by omega)
  have hh:=OMA.aQ.ew hm A B D
  rw [jb A B D h,zero_sub] at hh
  have bound:=(abs_le.mp hh).1
  have small:=gZ a0 hq hd
  change -(4/(m:ℝ)*Real.sqrt q)≤-(2*q)-2*aU A B D at bound
  have scale:q*(1-2*δ^2)≤-(aU A B D):=by
    rw [show 4/(m:ℝ)*Real.sqrt q=2*(2/(m:ℝ)*Real.sqrt q) by ring] at bound
    linarith only [bound,small]
  calc
    _=((m:ℝ)-1)^2*(q*(1-2*δ^2)):=by ring
    _≤ ((m:ℝ)-1)^2*(-aU A B D):=mul_le_mul_of_nonneg_left scale (sq_nonneg _)
    _=_:=by ring
end OMA.ai
end
section
open Filter Finset OMA.ax OMA.bm
namespace OMA.ai
noncomputable def bR {m:ℕ} (p q:Fin m→ℝ):ℝ:=∑i,p i*q i
theorem kn:∀ᶠ m:ℕ in atTop,
    ∀ (A B:Set (alternatingGroup (Fin m))) {a b δ L:ℝ} (f g:Bool),
    0<a1 A→a1 A≤a→0<a1 B→a1 B≤b→
    0≤δ→Real.log (1/a1 A)≤L→Real.log (1/a1 B)≤L→
    bR (av A a f) (av B b g)≤
      bR (a5 A a (δ*m*a1 A) f) (a5 B b (δ*m*a1 B) g)+
      24*δ*m^2*a1 A*a1 B*L:=by
  filter_upwards [i9] with m h
  intro A B a b δ L f g ha a0 hb aa ab la lb
  have h₁:=h A B a b (δ*m*a1 A) (δ*m*a1 B) f g ha a0 hb aa
    (by positivity) (by positivity)
  have g₁:=mul_le_mul_of_nonneg_left lb
    (show 0≤δ*m*a1 A*(12*m*a1 B) by positivity)
  have g₂:=mul_le_mul_of_nonneg_left la
    (show 0≤δ*m*a1 B*(12*m*a1 A) by positivity)
  unfold bR a5
  dsimp only at h₁
  linarith only [h₁,g₁,g₂]
noncomputable def dv {m:ℕ} (A B D:Set (alternatingGroup (Fin m)))
    (a b d δ:ℝ):ℝ:=
  let ra:=a5 A a (δ*m*a1 A)
  let rb:=a5 B b (δ*m*a1 B)
  let rd:=a5 D d (δ*m*a1 D)
  a1 B*bR (ra true) (rd true)+a1 A*bR (rb false) (rd false)+
    a1 D*bR (rb true) (ra false)
theorem iW:∀ᶠ m:ℕ in atTop,
    ∀ (A B D:Set (alternatingGroup (Fin m))) {a b d δ L:ℝ},
    0<a1 A→a1 A≤a→0<a1 B→a1 B≤b→
    0<a1 D→a1 D≤d→0≤δ→
    Real.log (1/a1 A)≤L→Real.log (1/a1 B)≤L→
    Real.log (1/a1 D)≤L→ (∀x∈A,∀y∈B,x*y∉D)→
    let q:=a1 A*a1 B*a1 D
    1≤ (m:ℝ)^2*δ^4*q→
    bO (ao B) (ao A) (ao D) b a d≤
      50*m^2*q*L*Real.sqrt δ→
    ((m:ℝ)-1)^2*q*(1-2*δ^2)≤dv A B D a b d δ+
      (72*δ*L+50*L*Real.sqrt δ)*m^2*q:=by
  filter_upwards [kn,eventually_ge_atTop 10] with m trim hm
  intro A B D a b d δ L ha a0 hb aa hd ab af la lb ld free
  dsimp only
  intro dense small
  have sig:=gw hm A B D δ free dense
  have tr:=gB (by omega :2≤ m) A B D (ha.le.trans a0)
    (hb.le.trans aa) (hd.le.trans ab) ha hb hd
  have an:=mul_le_mul_of_nonneg_left (trim A D true true ha a0 hd ab af la ld) hb.le
  have ar:=mul_le_mul_of_nonneg_left (trim B D false false hb aa hd ab af lb ld) ha.le
  have aN:=mul_le_mul_of_nonneg_left (trim B A true false hb aa ha a0 af lb la) hd.le
  simp only [dv,bR] at *
  linarith only [sig,tr,an,ar,aN,small]
end OMA.ai
end
section
open Filter Finset Green4 OMA.ax
namespace OMA.ai
private theorem ix {n δ L ε q v:ℝ} (hn:2≤n)
    (hd:0≤δ) (hL:0≤L) (hq:0≤q)
    (aa:2*δ^2+4*(72*δ*L+50*L*Real.sqrt δ)≤ε)
    (h: (n-1)^2*q*(1-2*δ^2)≤v+(72*δ*L+50*L*Real.sqrt δ)*n^2*q):
    (1-ε)*(n-1)^2*q≤v:=by
  let E:=72*δ*L+50*L*Real.sqrt δ
  have hE:0≤E:=by dsimp [E];positivity
  have a0:n^2≤4*(n-1)^2:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0≤3*n-2 by linarith)]
  have es:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a0 hE) hq
  have ls:=mul_le_mul_of_nonneg_right aa (mul_nonneg (sq_nonneg (n-1)) hq)
  dsimp only [E] at es
  linarith only [ls,es,h]
theorem ee:∀ᶠ n:ℕ in atTop,
    ∀ (A C:Set (alternatingGroup (Fin n))) (δ L ε:ℝ),
    let a:=a1 A
    let c:=a1 C
    let tA:=aF n δ a a c
    let tC:=aF n δ c a a
    0≤δ→0≤L→L≤n*δ→0<a→0<c→
    Real.log (1/a)≤L→Real.log (1/c)≤L→a≤tA→c≤tC→
    ProdFree A→C⊆A→1≤ (n:ℝ)^2*δ^4*(a*a*c)→
    2*δ^2+4*(72*δ*L+50*L*Real.sqrt δ)≤ε→
    (1-ε)*((n:ℝ)-1)^2*(a*a*c)≤dv A A C tA tA tC δ:=by
  filter_upwards [gb,iW,eventually_ge_atTop 2] with n weak a0 hn
  intro A C δ L ε a c tA tC hd hL aa ha hc la lc eA eC free sub dense small
  have wh:=weak A A C δ L hd hL aa ha ha hc la la lc eA eA eC
  have h:=a0 A A C ha eA ha eA hc eC hd la la lc
    (fun x hx y hy ab=>free x hx y hy (sub ab)) dense (by linarith only [wh])
  exact ix (by exact_mod_cast hn) hd hL (by positivity) small h
theorem jd:∀ᶠ n:ℕ in atTop,
    ∀ (A:Set (alternatingGroup (Fin n))) (δ L ε:ℝ),
    let a:=a1 A
    let t:=aF n δ a a a
    let s:=δ*n*a
    0≤δ→0≤L→L≤n*δ→0<a→
    Real.log (1/a)≤L→a≤t→ProdFree A→
    1≤ (n:ℝ)^2*δ^4*(a*a*a)→2*δ^2+4*(72*δ*L+50*L*Real.sqrt δ)≤ε→
    (1-ε)*(((n:ℝ)-1)*a)^2≤∑i,
      (a5 A t s false i^2+a5 A t s true i^2+
       a5 A t s false i*a5 A t s true i):=by
  filter_upwards [ee] with n a0
  intro A δ L ε a t s hd hL aa ha la ea pf dense small
  have h:=a0 A A δ L ε hd hL aa ha ha la la ea ea pf Set.Subset.rfl dense small
  change (1-ε)*((n:ℝ)-1)^2*(a*a*a)≤
    a* (∑i,a5 A t s true i*a5 A t s true i)+
    a* (∑i,a5 A t s false i*a5 A t s false i)+
    a* (∑i,a5 A t s true i*a5 A t s false i) at h
  apply le_of_mul_le_mul_left _ ha
  simp only [Finset.sum_add_distrib,mul_add,sq]
  simpa only [sq,mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using h
theorem iT:∀ᶠ n:ℕ in atTop,
    ∀ (A C:Set (alternatingGroup (Fin n))) (δ L:ℝ),
    let a:=a1 A
    let c:=a1 C
    let tA:=aF n δ a a c
    let tC:=aF n δ c a a
    0≤δ→0≤L→L≤n*δ→0<a→0<c→
    Real.log (1/a)≤L→Real.log (1/c)≤L→a≤tA→c≤tC→
    ProdFree A→C⊆A→1≤ (n:ℝ)^2*δ^4*(a*a*c)→
    2*δ^2+4*(72*δ*L+50*L*Real.sqrt δ)≤1/4→
    c3 A C tA (δ*n*a) tC (δ*n*c):=by
  filter_upwards [ee,eventually_ge_atTop 10] with n a0 hn
  intro A C δ L a c tA tC hd hL aa ha hc la lc eA eC pf sub dense small
  have h:=a0 A C δ L (1/4) hd hL aa ha hc la lc eA eC pf sub dense small
  have af: (10:ℝ)≤n:=by exact_mod_cast hn
  have ab: (n:ℝ)^2/2≤ (1-1/4)*((n:ℝ)-1)^2:=by
    nlinarith only [sq_nonneg ((n:ℝ)-10),af]
  have h0:=(mul_le_mul_of_nonneg_right ab (show 0≤a*a*c by positivity)).trans h
  have h1:=mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg n: (0:ℝ)≤n)
  let u:=a5 A tA (δ*n*a)
  let v:=a5 C tC (δ*n*c)
  change n*(n^2/2*(a*a*c))≤ (n:ℝ)*(a*(∑i,u true i*v true i)+
    a*(∑i,u false i*v false i)+c*(∑i,u true i*u false i)) at h1
  change ((n:ℝ)*a)^2*(n*c)/2≤ (n*a)*(∑i,u true i*v true i)+
    (n*c)*(∑i,u false i*u true i)+ (n*a)*(∑i,u false i*v false i)
  have cross: (∑i,u false i*u true i)=∑i,u true i*u false i:=by
    apply Finset.sum_congr rfl;intro i _;ac_rfl
  rw [cross]
  linarith only [h1]
end OMA.ai
end
section
open Filter
namespace OMA.ai
noncomputable def delta (n:ℕ):ℝ:=1/(100*Real.log n^6)
theorem je {L d:ℝ} (hL:1≤L) (hd:0≤d) (small:d*L^6≤1):
    2*d^2+4*(72*d*L+50*L*Real.sqrt d)≤490/L:=by
  have L0:0<L:=by linarith
  have root:Real.sqrt d*L^3≤1:=by
    apply le_of_pow_le_pow_left₀ (by decide :2≠0) (by norm_num)
    simpa only [mul_pow,Real.sq_sqrt hd,←pow_mul,show 3*2=6 by decide,one_pow] using small
  have af:d*L^3≤1:=(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide :3≤6)) hd).trans small
  have a0:d*L^2≤1:=(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide :2≤6)) hd).trans small
  have d1:d≤1:=by have :=mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n:=6)) hd;simpa using this.trans small
  have ab:Real.sqrt d*L^2≤1:=(mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hL (by decide :2≤3)) (Real.sqrt_nonneg d)).trans root
  have dL:d*L≤1:=by
    have h:=mul_le_mul_of_nonneg_left (show L≤L^2 by nlinarith) hd
    exact h.trans a0
  have aa:d*(d*L)≤1:=(mul_le_mul_of_nonneg_right d1 (mul_nonneg hd L0.le)).trans (by simpa using dL)
  apply (le_div_iff₀ L0).mpr
  nlinarith only [a0,ab,aa]
theorem iy {ρ:ℝ} (af:0<ρ):∀ᶠ n:ℕ in atTop,
    1≤Real.log n∧0<delta n∧delta n≤1/100∧Real.log n≤n*(2*delta n)∧
      2*(2*delta n)^2+4*(72*(2*delta n)*Real.log n+50*Real.log n*Real.sqrt (2*delta n))≤ρ:=by
  have ab:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hn:=OMA.al.c8 100 7 (show (0:ℝ)<1 by norm_num)
  filter_upwards [ab.eventually (eventually_ge_atTop 1),
    ab.eventually (eventually_ge_atTop (490/ρ)),hn] with n hl a0 hg
  change 1≤Real.log (n:ℝ) at hl
  change 490/ρ≤Real.log (n:ℝ) at a0
  simp only [Real.rpow_zero,Real.rpow_one,mul_one] at hg
  let L:=Real.log n
  change 1≤L at hl
  change 490/ρ≤L at a0
  change 100*L^7<n at hg
  have pos:0<L:=by linarith
  have aa:0<100*L^6:=by positivity
  have hd:0<delta n:=by unfold delta;exact one_div_pos.mpr aa
  have upper:delta n≤1/100:=by
    apply one_div_le_one_div_of_le (by norm_num)
    change 100≤100*L^6
    nlinarith only [one_le_pow₀ hl (n:=6)]
  refine ⟨hl,hd,upper,?_,?_⟩
  · change L≤ (n:ℝ)*(2*(1/(100*L^6)))
    rw [show (n:ℝ)*(2*(1/(100*L^6)))=(2*n)/(100*L^6) by ring]
    apply (le_div_iff₀ aa).mpr
    nlinarith only [hg,Nat.cast_nonneg (α:=ℝ) n]
  · have d6: (2*delta n)*L^6≤1:=by
      change (2*(1/(100*L^6)))*L^6≤1
      rw [show (2*(1/(100*L^6)))*L^6=2/100 by field_simp [pos.ne']]
      norm_num
    apply (je hl (by positivity) d6).trans
    exact (div_le_iff₀ pos).mpr (by linarith only [(div_le_iff₀ af).mp a0])
theorem gE:∀ᶠ n:ℕ in atTop,
    2*(1/10000:ℝ)+3*(2*delta n)+4/n≤1/200:=by
  have aa:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [aa.eventually (eventually_ge_atTop 100),
    eventually_ge_atTop (10000:ℕ)] with n hl hn
  change 100≤Real.log (n:ℝ) at hl
  have a0: (10000:ℝ)≤n:=by exact_mod_cast hn
  have l6:100≤Real.log (n:ℝ)^6:=by
    have h:100≤ (100:ℝ)^6:=by norm_num
    exact h.trans (pow_le_pow_left₀ (by norm_num) hl 6)
  have hd:delta n≤1/10000:=by
    apply one_div_le_one_div_of_le (by norm_num)
    change 10000≤100*Real.log (n:ℝ)^6
    linarith only [l6]
  have ht: (4:ℝ)/n≤4/10000:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) a0
  linarith
end OMA.ai
end
section
open Filter Finset Green4 OMA.ax
namespace OMA.ai
private theorem dH {n:ℕ} (hn:2≤n) (A:Set (alternatingGroup (Fin n))) {q:ℝ}
    (hq:0<q) (h: (n:ℝ)^(-(2:ℝ)/3)/q^2≤a8 A):
    (n:ℝ)^(-(2:ℝ)/3)/(2*q^2)≤a1 A:=by
  rw [b3 hn] at h
  have split: (n:ℝ)^(-(2:ℝ)/3)/(2*q^2)=((n:ℝ)^(-(2:ℝ)/3)/q^2)/2:=by field_simp
  rw [split]
  linarith
private theorem db {n:ℕ} (A:Set (alternatingGroup (Fin n))) {d b c:ℝ}
    (hd:0<d) (af:d≤1) (r:bf n d (a1 A) b c):
    cu A (aF n d (a1 A) b c) (d*n*a1 A) d:=by
  rcases r with ⟨ha,aa,a0,ab,_⟩
  refine ⟨hd,af,ha.trans_le ab,?_,aa,a0⟩
  exact le_of_eq (by ring)
theorem eu:∀ᶠ n:ℕ in atTop,dn n (delta n)∧dh n (delta n):=by
  filter_upwards [eventually_ge_atTop 5,gq,
    iy (show (0:ℝ)<1/10000 by norm_num),gE,
    jd,iT] with n hn param aS aW self bP
  let q:=delta n
  let d:=2*q
  let L:=Real.log n
  let r:=(n:ℝ)^(-(2:ℝ)/3)/(2*q^2)
  change 0<q∧q≤1/100∧0<r∧∀a b c:ℝ,r≤a→ r≤b→ r≤c→
    bf n d a b c∧bf n d b c a∧bf n d c a b∧
      1≤ (n:ℝ)^2*d^4*a*b*c at param
  obtain ⟨hq,bW,hr,ar⟩:=param
  change 1≤L∧0<q∧q≤1/100∧L≤n*d∧
    2*d^2+4*(72*d*L+50*L*Real.sqrt d)≤1/10000 at aS
  obtain ⟨bS,_,_,aP,err⟩:=aS
  have hL:0≤L:=by linarith
  have hd:0<d:=by dsimp [d];positivity
  have an:d≤1:=by dsimp [d];linarith
  have a0:2≤n:=by omega
  constructor
  · intro A pf scale
    let a:=a1 A
    have floor:r≤a:=dH a0 A hq scale
    obtain ⟨row,_,_,af⟩:=ar a a a floor floor floor
    let t:=aF n d a a a
    refine ⟨t,d*n*a,1/10000,d,db A hd an row,by norm_num,by norm_num,aW,?_,?_⟩
    · rw [b3 a0]
      dsimp only [t,aF,d,q,a]
      rw [min_self]
      exact le_of_eq (by ring)
    · apply self A d L (1/10000) hd.le hL aP row.1 row.2.2.2.2 row.2.2.2.1 pf _ err
      simpa only [mul_assoc] using af
  · intro A pf scale C sub bc
    let a:=a1 A
    let c:=a1 C
    have aN:r≤a:=dH a0 A hq scale
    have ba:r≤c:=dH a0 C hq bc.le
    have ca:c≤a:=by
      apply div_le_div_of_nonneg_right _ (by positivity :0≤ (n.factorial:ℝ))
      exact_mod_cast Set.ncard_le_ncard sub
    obtain ⟨aa,_,ab,af⟩:=ar a a c aN aN ba
    let ta:=aF n d a a c
    let tc:=aF n d c a a
    refine ⟨ta,d*n*a,d,tc,d*n*c,d,db A hd an aa,
      db C hd an ab,?_,?_,?_⟩
    · rw [b3 a0 A,b3 a0 C]
      change (n:ℝ)*q*(2*a)*(2*c)≤2*((n:ℝ)*(2*q)*a*min a c)
      rw [min_eq_right ca];exact le_of_eq (by ring)
    · rw [b3 a0 A,b3 a0 C]
      change (n:ℝ)*q*(2*a)*(2*c)≤2*((n:ℝ)*(2*q)*c*min a a)
      rw [min_self];exact le_of_eq (by ring)
    · apply bP A C d L hd.le hL aP aa.1 ab.1 aa.2.2.2.2 ab.2.2.2.2
        aa.2.2.2.1 ab.2.2.2.1 pf sub _ (err.trans (by norm_num))
      simpa only [mul_assoc] using af
theorem iB:OMA.aY.H1:=
  fL ⟨6,eu.mono fun _ h=>h.1⟩
    ⟨6,eu.mono fun _ h=>h.2⟩
end OMA.ai
end
theorem OMA.Green4Completed.kg:OMA.aY.H1:=OMA.ai.iB
end
theorem kv:OMA.bg.H2:=
  OMA.aY.main OMA.Green4Completed.kg OMA.ai.j4
end
section
open Filter renaming atTop→𝒾,eventually_ge_atTop→𝓈,Tendsto→𝓼
open Finset renaming mem_filter→𝒜,univ→𝒞,mem_univ→𝒥,mem_sdiff→𝒦,sum_const→𝒩,mem_union_right→𝒬,sum_le_sum→𝒯,sum_congr→𝒰,mem_product→𝒱,card_le_card→𝒲,mem_image→𝒳,card_image_of_injective→𝒴,mem_union_left→𝒵,mem_biUnion→𝒷,disjoint_left→𝒹,card_sdiff_add_card_inter→𝒻,notMem_empty→𝒽,mem_singleton→𝒿,mem_image_of_mem→𝓀,filter_subset→𝓁,sum_filter→𝓅,mem_insert→𝓆,sum_comm→𝓉,mem_union→𝓋,card_sdiff→𝓍,inter_subset_left→𝓐,coe_singleton→𝓒,card_union_le→𝓓,mem_powersetCard→𝓔,inter_univ→𝓖,card_product→𝓘,card_univ→𝓛,card_powersetCard→𝓠,sum_div→𝓢,sum_le_sum_of_subset_of_nonneg→𝓣,card_biUnion→𝓥,mem_inter→𝓦,mem_erase→𝓧,card_pair→𝓨,mul_sum→𝓩,card_empty→𝓫,disjoint_singleton_left→𝓱,mem_insert_self→𝓲,card_bij→𝓳,coe_insert→𝓵,filter_mem_eq_inter→𝓶,mem_singleton_self→𝓷,card_filter→𝓹,card_eq_sum_ones→𝓻,inter_comm→𝓽,inter_eq_right→𝓿,card_image_le→𝔀,card_erase_le→𝔁,card_union_of_disjoint→𝔂,notMem_erase→𝔄,sum_product→𝔈,sum_product_right→𝔉,card_erase_of_mem→𝔊,mem_of_mem_erase→𝔎,disjoint_right→𝔒,card_singleton→𝔓,range→𝔛,exists_subset_card_eq→𝔞,card_insert_of_notMem→𝔟,mem_coe→𝔡,card_image_of_injOn→𝔢,mem_insert_of_mem→𝔤,sum_sub_distrib→𝔧,sum_add_distrib→𝔨,card_biUnion_le→𝔩,card_le_univ→𝔭,sum_mul→𝔶,mem_Icc→𝔷,sum_product'→𝕒,sum_nonneg→𝕓,sum_ite→𝕔,subset_sdiff→𝕕,subset_insert→𝕖,single_le_sum→𝕗,sdiff_subset→𝕘,sdiff_eq_empty_iff_subset→𝕙,prod_le_prod'→𝕚,prod_le_prod→𝕛,prod_div_distrib→𝕜,prod_const→𝕝,one_lt_card→𝕞,one_le_card→𝕟,mem_range→𝕠,mem_powerset→𝕡,inter_subset_right→𝕢,inter_subset_inter→𝕣,inter_eq_left→𝕤,induction_on→𝕥,erase_subset→𝕦,disjoint_union_left→𝕧,disjoint_insert_left→𝕨,disjoint_filter→𝕩,disjoint_empty_left→𝕪,coe_union→𝕫,coe_subset→𝕬,coe_sdiff→𝕭,card_union_add_card_inter→𝕮,card_sdiff_add_card_eq_card→𝕯,card_range→𝕰,card_powerset→𝕱,card_filter_le→𝕲,card_eq_zero→𝕳,Icc→𝕴
open Fintype renaming card→𝒪,card_fin→𝓚,card_congr→𝔇,card_coe→𝔍,card_perm→𝔙,equivOfCardEq→𝕎,card_eq→𝕏,bijective_iff_injective_and_card→𝕐
open Function renaming update_of_ne→𝓎,update→𝓏,onFun→𝓜,Injective→𝔘,update_self→𝔦,comp_def→𝕊,Surjective→𝕌,Bijective→𝕍
open Int renaming units_eq_one_or→𝔯
open Nat renaming cast_nonneg→𝒸,cast_sub→𝓃,factorial_pos→𝓇,descFactorial_succ→𝓌,factorial_succ→𝓡,descFactorial_pos→𝓪,cast_sum→𝓭,cast_mul→𝓮,factorial_mul_descFactorial→𝓯,descFactorial_eq_prod_range→𝓰,cast_zero→𝔏,card_eq_fintype_card→𝔐,descFactorial_eq_factorial_mul_choose→𝔖,factorial→𝔚,choose_pos→𝔥,exists_eq_add_of_le→𝔬,sub_le→𝔰,eq_zero_or_pos→𝔲,factorial_le→𝔾,cast_prod→𝕀,sub_zero→𝕂,le_sqrt→𝕄,cast_le→𝕆
open Real renaming sqrt→𝒢,exp→𝒶,mul_self_sqrt→𝓂,sqrt_pos→𝓗,sqrt_le_sqrt→𝓬,sqrt_sq→𝓸,exp_le_exp→𝓺,sq_sqrt→𝓾,add_one_le_exp→𝔅,exp_pos→𝔑,exp_nonneg→𝔔,rpow_pos_of_pos→𝔗,exp_neg→𝔜,exp_add→𝔫,exp_le_one_iff→𝔮,sqrt_eq_rpow→𝔱,sqrt_nonneg→𝔴,exp_nat_mul→𝔵,tendsto_sqrt_atTop→𝕵,sum_le_exp_of_nonneg→𝕶,sqrt_div→𝕷,rpow_nonneg→𝕸,rpow_natCast→𝕹,rpow_mul→𝕺,rpow_add→𝕻,exp_one_lt_d9→𝕼
open Set renaming PairwiseDisjoint→𝓊,mem_singleton_iff→𝓑,InjOn→𝓙,mem_insert_iff→𝓴,ncard_coe_finset→𝔃,ncard_image_of_injective→𝔣,mem_image→𝔪,disjoint_left→𝔳,mem_setOf_eq→𝔸,coe_toFinset→𝔹
namespace OMA.fc
open scoped BigOperators
open Filter Finset Green4 Set
section Counting
variable {n:ℕ}
private abbrev Alt (n:ℕ):=alternatingGroup (Fin n)
private lemma dj {a b r:ℕ} (h:a≤b):a.descFactorial r≤b.descFactorial r:=by
  rw [𝓰,𝓰]
  exact 𝕚 fun i _=>by omega
private lemma c5 (hn:2≤n):2*𝒪 (Alt n)=n.factorial:=by
  have aa:𝕌 (Equiv.Perm.sign:Equiv.Perm (Fin n)→*ℤˣ):=by
    intro u
    rcases 𝔯 u with rfl | rfl
    · exact ⟨1,map_one _⟩
    · refine ⟨Equiv.swap ⟨0,by omega⟩ ⟨1,by omega⟩, ?_⟩
      exact Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  have ab: (alternatingGroup (Fin n)).index=2:=by
    change (Equiv.Perm.sign:Equiv.Perm (Fin n)→*ℤˣ).ker.index=2
    rw [Subgroup.index_ker]
    have a0: (Equiv.Perm.sign:Equiv.Perm (Fin n)→*ℤˣ).range= ⊤ :=
      MonoidHom.range_eq_top.mpr aa
    rw [a0]
    simp [𝔐]
  have hmul:=Subgroup.card_mul_index (alternatingGroup (Fin n))
  rw [𝔐,𝔐,𝔙,𝓚,ab] at hmul
  dsimp only [Alt]
  omega
private lemma bb (hn:2≤n):0<𝒪 (Alt n):=by
  have h:=c5 hn
  have hf:2≤n.factorial:=by
    calc 2=(2:ℕ).factorial:=by decide
      _≤n.factorial:=𝔾 hn
  omega
private lemma di (U:Finset (Fin n)) (f:Fin n→Fin n)
    (hf:𝓙 f (U:Set (Fin n))):
    (𝒞.filter fun π:Equiv.Perm (Fin n)=>∀u∈U,π u=f u).card=
      (n-U.card).factorial:=by
  classical
  let V:Finset (Fin n):=U.image f
  have ba:U.card=V.card:=(𝔢 hf).symm
  have ar: (𝒞\U).card=(𝒞\V).card:=by
    rw [𝓍,𝓖,𝓍,𝓖,ba]
  have an:𝒪 {x:Fin n//x∉U}=𝒪 {y:Fin n//y∉V}:=by
    have h1:𝒪 {x:Fin n//x∉U}=(𝒞\U).card:=by
      rw [←𝔍];apply 𝔇
      exact { toFun:=fun x=> ⟨x.1,𝒦.mpr ⟨𝒥 _,x.2⟩⟩
              invFun:=fun x=> ⟨x.1,(𝒦.mp x.2).2⟩
              left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    have h2:𝒪 {y:Fin n//y∉V}=(𝒞\V).card:=by
      rw [←𝔍];apply 𝔇
      exact { toFun:=fun x=> ⟨x.1,𝒦.mpr ⟨𝒥 _,x.2⟩⟩
              invFun:=fun x=> ⟨x.1,(𝒦.mp x.2).2⟩
              left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    rw [h1,h2,ar]
  let aS: {x:Fin n//x∉U}≃ {y:Fin n//y∉V}:=𝕎 an
  let af: {x:Fin n//x∈U}≃ {y:Fin n//y∈V}:=
    Equiv.ofBijective (fun x=> ⟨f x.1,𝓀 f x.2⟩) ⟨
      fun a b h=>Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h)),
      fun y=>by
        obtain ⟨u,hu,heq⟩:=𝒳.mp y.2
        exact ⟨⟨u,hu⟩,Subtype.ext heq⟩⟩
  let π₀:Equiv.Perm (Fin n):=
    (Equiv.sumCompl (· ∈U)).symm.trans ((Equiv.sumCongr af aS).trans (Equiv.sumCompl (· ∈V)))
  have ab:∀u∈U,π₀ u=f u:=by
    intro u hu
    simp [π₀,Equiv.sumCompl_symm_apply_of_pos hu,af]
    rfl
  let S:=𝒞.filter fun π:Equiv.Perm (Fin n)=>∀u∈U,π u=f u
  let H:=𝒞.filter fun τ:Equiv.Perm (Fin n)=>∀u∈U,τ u=u
  have aW:S.card=H.card:=by
    refine 𝓳 (fun π _=>π₀⁻¹*π) ?_ ?_ ?_
    · intro π hπ
      rw [𝒜] at hπ⊢
      refine ⟨𝒥 _,fun u hu=> ?_⟩
      change π₀⁻¹ (π u)=u
      rw [hπ.2 u hu,←ab u hu]
      exact Equiv.symm_apply_apply π₀ u
    · intro π₁ _ π₂ _ h;exact mul_left_cancel h
    · intro τ a0
      rw [𝒜] at a0
      refine ⟨π₀*τ,𝒜.mpr ⟨𝒥 _,fun u hu=> ?_⟩,by simp⟩
      change π₀ (τ u)=f u
      rw [a0.2 u hu,ab u hu]
  have hH:H.card=𝒪 (Equiv.Perm {x:Fin n//x∉U}):=by
    rw [←𝓛]
    refine 𝓳 (fun τ a0=>Equiv.ofBijective
        (fun x: {x:Fin n//x∉U}=> ⟨τ x.1,fun aa=>x.2 (by
          have h1:τ (τ x.1)=τ x.1:=(𝒜.mp a0).2 (τ x.1) aa
          have h2:τ x.1=x.1:=τ.injective h1
          rwa [←h2])⟩)
        ⟨fun a b h=>Subtype.ext (τ.injective (congrArg Subtype.val h)),
         fun y=> ⟨⟨τ.symm y.1,fun aa=>y.2 (by
           have h1:τ (τ.symm y.1)=τ.symm y.1:=(𝒜.mp a0).2 (τ.symm y.1) aa
           have h2:y.1=τ.symm y.1:=by simpa using h1
           rwa [h2])⟩,Subtype.ext (by simp)⟩⟩) ?_ ?_ ?_
    · intro _ _;exact 𝒥 _
    · intro τ₁ aN τ₂ aP heq
      refine Equiv.ext fun x=> ?_
      by_cases hx:x∈U
      · rw [(𝒜.mp aN).2 x hx,(𝒜.mp aP).2 x hx]
      · exact congrArg (fun σ=> (σ ⟨x,hx⟩).1) heq
    · intro σ _
      let τ:Equiv.Perm (Fin n):=
        (Equiv.sumCompl (· ∈U)).symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans (Equiv.sumCompl (· ∈U)))
      refine ⟨τ,𝒜.mpr ⟨𝒥 _,fun u hu=> ?_⟩, ?_⟩
      · simp [τ,Equiv.sumCompl_symm_apply_of_pos hu]
      · ext ⟨x,hx⟩
        simp [τ]
  rw [aW,hH,𝔙]
  have hc:𝒪 {x:Fin n//x∉U}=n-U.card:=by
    have h1:𝒪 {x:Fin n//x∉U}=(𝒞\U).card:=by
      rw [←𝔍];apply 𝔇
      exact { toFun:=fun x=> ⟨x.1,𝒦.mpr ⟨𝒥 _,x.2⟩⟩
              invFun:=fun x=> ⟨x.1,(𝒦.mp x.2).2⟩
              left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    rw [h1,𝓍,𝓖,𝓛,𝓚]
  rw [hc]
private lemma bI (U:Finset (Fin n)) (hU:U.card+2≤n)
    (f:Fin n→Fin n) (hf:𝓙 f (U:Set (Fin n))):
    2* (𝒞.filter fun π:Alt n=>∀u∈U,π.1 u=f u).card=
      (n-U.card).factorial:=by
  classical
  let S:=𝒞.filter fun π:Equiv.Perm (Fin n)=>∀u∈U,π u=f u
  let ab:=S.filter fun π=>Equiv.Perm.sign π=1
  let af:=S.filter fun π=>Equiv.Perm.sign π=-1
  have hA: (𝒞.filter fun π:Alt n=>∀u∈U,π.1 u=f u).card=ab.card:=by
    refine 𝓳 (fun π _=>π.1) ?_ ?_ ?_
    · intro π hπ
      rw [𝒜] at hπ
      exact 𝒜.mpr ⟨𝒜.mpr ⟨𝒥 _,hπ.2⟩,
        Equiv.Perm.mem_alternatingGroup.mp π.2⟩
    · intro π₁ _ π₂ _ h;exact Subtype.ext h
    · intro π hπ
      obtain ⟨aa,a0⟩:=𝒜.mp hπ
      exact ⟨⟨π,Equiv.Perm.mem_alternatingGroup.mpr a0⟩,
        𝒜.mpr ⟨𝒥 _,(𝒜.mp aa).2⟩,rfl⟩
  have aW:2≤ (𝒞\U).card:=by
    rw [𝓍,𝓖,𝓛,𝓚];omega
  obtain ⟨a,ha,b,hb,hab⟩:=𝕞.mp (by omega :1< (𝒞\U).card)
  have aP:a∉U:=(𝒦.mp ha).2
  have aS:b∉U:=(𝒦.mp hb).2
  let t:Equiv.Perm (Fin n):=Equiv.swap a b
  have aN:Equiv.Perm.sign t=-1:=Equiv.Perm.sign_swap hab
  have ba:ab.card=af.card:=by
    refine 𝓳 (fun π _=>π*t) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨aa,a0⟩:=𝒜.mp hπ
      refine 𝒜.mpr ⟨𝒜.mpr ⟨𝒥 _,fun u hu=> ?_⟩, ?_⟩
      · change π (t u)=f u
        have an:u≠a:=fun h=>aP (h▸hu)
        have ar:u≠b:=fun h=>aS (h▸hu)
        rw [Equiv.swap_apply_of_ne_of_ne an ar]
        exact (𝒜.mp aa).2 u hu
      · rw [map_mul,a0,aN,one_mul]
    · intro π₁ _ π₂ _ h;exact mul_right_cancel h
    · intro π hπ
      obtain ⟨aa,a0⟩:=𝒜.mp hπ
      refine ⟨π*t,𝒜.mpr ⟨𝒜.mpr ⟨𝒥 _,fun u hu=> ?_⟩, ?_⟩, ?_⟩
      · change π (t u)=f u
        have an:u≠a:=fun h=>aP (h▸hu)
        have ar:u≠b:=fun h=>aS (h▸hu)
        rw [Equiv.swap_apply_of_ne_of_ne an ar]
        exact (𝒜.mp aa).2 u hu
      · rw [map_mul,a0,aN];decide
      · simp [mul_assoc,t]
  have bc:ab.card+af.card=S.card:=by
    rw [←𝔂]
    · congr 1;ext π
      simp only [ab,af,𝓋,𝒜]
      constructor
      · rintro (⟨h,_⟩ | ⟨h,_⟩)<;>exact h
      · intro h
        rcases 𝔯 (Equiv.Perm.sign π) with hs | hs
        · exact Or.inl ⟨h,hs⟩
        · exact Or.inr ⟨h,hs⟩
    · rw [𝕩];intro π _ h1 h2;rw [h1] at h2;exact absurd h2 (by decide)
  rw [hA]
  have hS:S.card=(n-U.card).factorial:=di U f hf
  omega
private noncomputable def μ (S:Finset (Alt n)):ℝ:=
  (S.card:ℝ)/ (𝒪 (Alt n):ℝ)
private lemma bt (S:Finset (Alt n)):0≤μ S:=by
  unfold μ;positivity
private lemma kV (S:Finset (Alt n)):μ S≤1:=by
  unfold μ
  rcases 𝔲 (𝒪 (Alt n)) with h0 | a0
  · rw [h0];simp
  · rw [div_le_one (by exact_mod_cast a0)]
    exact_mod_cast (𝔭 S)
private lemma aG {S T:Finset (Alt n)} (h:S⊆T):μ S≤μ T:=by
  unfold μ
  exact div_le_div_of_nonneg_right (by exact_mod_cast 𝒲 h) (𝒸 _)
private lemma b6 (S T:Finset (Alt n)):μ (S∪T)≤μ S+μ T:=by
  unfold μ
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast 𝓓 S T) (𝒸 _)
private lemma b5 {ι:Type*} [DecidableEq ι] (I:Finset ι) (f:ι→Finset (Alt n)):
    μ (I.biUnion f)≤∑i∈I,μ (f i):=by
  unfold μ
  rw [←𝓢]
  exact div_le_div_of_nonneg_right (by exact_mod_cast 𝔩) (𝒸 _)
private lemma kR {ι:Type*} (I:Finset ι) (f:ι→Finset (Alt n))
    (a0: (I:Set ι).PairwiseDisjoint f):
    μ (I.biUnion f)=∑i∈I,μ (f i):=by
  unfold μ
  rw [𝓥 a0,𝓭,𝓢]
private lemma kL (S:Finset (Alt n)) (σ:Alt n):
    μ (S.image (· *σ))=μ S:=by
  unfold μ
  rw [𝒴 _ (mul_left_injective σ)]
private lemma kN (S:Finset (Alt n)) (σ:Alt n):
    μ (S.image (σ* ·))=μ S:=by
  unfold μ
  rw [𝒴 _ (mul_right_injective σ)]
private lemma kU (S T:Finset (Alt n)):μ (S\T)=μ S-μ (S∩T):=by
  unfold μ
  have h:=𝒻 S T
  have hR: ((S\T).card:ℝ)+ ((S∩T).card:ℝ)=(S.card:ℝ):=by exact_mod_cast h
  rw [←sub_div,show (S.card:ℝ)- ((S∩T).card:ℝ)=((S\T).card:ℝ) by linarith]
private lemma dJ (hn:2≤n) (U:Finset (Fin n)) (hU:U.card+2≤n)
    (f:Fin n→Fin n) (hf:𝓙 f (U:Set (Fin n))):
    μ (𝒞.filter fun π:Alt n=>∀u∈U,π.1 u=f u)=
      ((n-U.card).factorial:ℝ)/ (n.factorial:ℝ):=by
  unfold μ
  have h1:=bI U hU f hf
  have h2:=c5 hn
  have ab:2* ((𝒞.filter fun π:Alt n=>∀u∈U,π.1 u=f u).card:ℝ)=
      ((n-U.card).factorial:ℝ):=by exact_mod_cast h1
  have af:2* (𝒪 (Alt n):ℝ)=(n.factorial:ℝ):=by exact_mod_cast h2
  have aa: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb hn
  have a0: (0:ℝ)< (n.factorial:ℝ):=by exact_mod_cast 𝓇 n
  rw [div_eq_div_iff aa.ne' a0.ne']
  nlinarith
private lemma bk (hn:3≤n) (x y:Fin n):
    μ (𝒞.filter fun π:Alt n=>π.1 x=y)=1/ (n:ℝ):=by
  have h:=dJ (by omega) {x} (by simp;omega) (fun _=>y) (by simp)
  have a0: (𝒞.filter fun π:Alt n=>∀u∈ ({x}:Finset (Fin n)),π.1 u=y)=
      (𝒞.filter fun π:Alt n=>π.1 x=y):=by
    ext π;simp
  rw [a0] at h
  rw [h,𝔓]
  have aa:n.factorial=n* (n-1).factorial:=by
    cases n with
    | zero=>omega
    | succ m=>simp [𝓡]
  rw [aa,𝓮]
  have h1: (0:ℝ)< ((n-1).factorial:ℝ):=by exact_mod_cast 𝓇 (n-1)
  have h2: (0:ℝ)< (n:ℝ):=by positivity
  field_simp
private lemma bQ (hn:4≤n) {x₁ a0 aa ab:Fin n} (hx:x₁≠a0) (hy:aa≠ab):
    μ (𝒞.filter fun π:Alt n=>π.1 x₁=aa∧π.1 a0=ab)=
      1/ ((n:ℝ)* ((n:ℝ)-1)):=by
  classical
  let f:Fin n→Fin n:=fun u=>if u=x₁ then aa else ab
  have hf:𝓙 f (({x₁,a0}:Finset (Fin n)):Set (Fin n)):=by
    intro a ha b hb hab
    simp only [𝓵,𝓒,𝓴,𝓑] at ha hb
    rcases ha with rfl | rfl<;>rcases hb with rfl | rfl
    · rfl
    · simp [f,hx.symm] at hab;exact absurd hab hy
    · simp [f,hx.symm] at hab;exact absurd hab.symm hy
    · rfl
  have h:=dJ (by omega) {x₁,a0} (by rw [𝓨 hx];omega) f hf
  have af: (𝒞.filter fun π:Alt n=>∀u∈ ({x₁,a0}:Finset (Fin n)),π.1 u=f u)=
      (𝒞.filter fun π:Alt n=>π.1 x₁=aa∧π.1 a0=ab):=by
    ext π;simp [f,hx.symm]
  rw [af,𝓨 hx] at h
  rw [h]
  have an:n.factorial=n* (n-1)* (n-2).factorial:=by
    rcases 𝔬 hn with ⟨m,rfl⟩
    have : (4+m)-1=3+m:=by omega
    have : (4+m)-2=2+m:=by omega
    simp only [‹(4+m)-1=3+m›,‹(4+m)-2=2+m›]
    rw [show 4+m=(3+m)+1 by omega,𝓡,
      show 3+m=(2+m)+1 by omega,𝓡]
    ring
  rw [an]
  push_cast
  have ar: ((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [𝓃 (by omega)];simp
  rw [ar]
  have h1: (0:ℝ)< ((n-2).factorial:ℝ):=by exact_mod_cast 𝓇 (n-2)
  have h2: (0:ℝ)< (n:ℝ):=by positivity
  have h3: (0:ℝ)< (n:ℝ)-1:=by
    have : (4:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  field_simp
private lemma kt (hn:5≤n) {x₁ a0 aa ab af an:Fin n}
    (ar:x₁≠a0) (aN:x₁≠aa) (aP:a0≠aa)
    (aW:ab≠af) (ba:ab≠an) (bc:af≠an):
    μ (𝒞.filter fun π:Alt n=>π.1 x₁=ab∧π.1 a0=af∧π.1 aa=an)=
      1/ ((n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2)):=by
  classical
  let U:Finset (Fin n):={x₁,a0,aa}
  have aS:U.card=3:=by simp [U,ar,aN,aP]
  let f:Fin n→Fin n:=fun u=>if u=x₁ then ab else if u=a0 then af else an
  have hf:𝓙 f (U:Set (Fin n)):=by
    intro a ha b hb hab
    simp only [U,𝓵,𝓒,𝓴,𝓑] at ha hb
    rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl<;>
      simp [f,ar.symm,aN.symm,aP.symm] at hab
    all_goals first | rfl | exact absurd hab aW | exact absurd hab.symm aW |
      exact absurd hab ba | exact absurd hab.symm ba | exact absurd hab bc | exact absurd hab.symm bc
  have h:=dJ (by omega) U (by rw [aS];omega) f hf
  have bP: (𝒞.filter fun π:Alt n=>∀u∈U,π.1 u=f u)=
      (𝒞.filter fun π:Alt n=>π.1 x₁=ab∧π.1 a0=af∧π.1 aa=an):=by
    ext π;simp [U,f,ar.symm,aN.symm,aP.symm]
  rw [bP,aS] at h
  rw [h]
  have ca:n.factorial=n* (n-1)* (n-2)* (n-3).factorial:=by
    rcases 𝔬 hn with ⟨m,rfl⟩
    rw [show 5+m-1=4+m by omega,show 5+m-2=3+m by omega,show 5+m-3=2+m by omega]
    rw [show 5+m=(4+m)+1 by omega,𝓡,
      show 4+m=(3+m)+1 by omega,𝓡,
      show 3+m=(2+m)+1 by omega,𝓡]
    ring
  rw [ca];push_cast
  have bS: ((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [𝓃 (by omega)];simp
  have bW: ((n-2:ℕ):ℝ)=(n:ℝ)-2:=by rw [𝓃 (by omega)];simp
  rw [bS,bW]
  have h1: (0:ℝ)< ((n-3).factorial:ℝ):=by exact_mod_cast 𝓇 (n-3)
  have h2: (0:ℝ)< (n:ℝ):=by positivity
  have h3: (0:ℝ)< (n:ℝ)-1:=by
    have : (5:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  have h4: (0:ℝ)< (n:ℝ)-2:=by
    have : (5:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  field_simp
private lemma c6 (U A B:Finset (Fin n)) (aP:Disjoint U A)
    (dc:U.card+A.card+2≤n) (f:Fin n→Fin n) (hf:𝓙 f (U:Set (Fin n))):
    2* (𝒞.filter fun π:Alt n=> (∀u∈U,π.1 u=f u)∧∀a∈A,π.1 a∉B).card=
      ((𝒞\ (U.image f∪B)).card.descFactorial A.card)* (n-U.card-A.card).factorial:=by
  classical
  induction A using 𝕥 generalizing U f with
  | empty=>
    simp only [𝒽,false_implies,implies_true,and_true,𝓫,
      Nat.descFactorial_zero,one_mul,𝕂]
    exact bI U (by simpa using dc) f hf
  | @insert a A' haA ih=>
    have af:a∉U:=fun h=>𝒹.mp aP h (𝓲 a A')
    have bS:Disjoint (insert a U) A':=by
      rw [𝕨]
      exact ⟨haA,Disjoint.mono_right (𝕖 a A') aP⟩
    have aS: (insert a U).card=U.card+1:=𝔟 af
    have aW: (insert a A').card=A'.card+1:=𝔟 haA
    let R:=𝒞\ (U.image f∪B)
    let S:=𝒞.filter fun π:Alt n=> (∀u∈U,π.1 u=f u)∧∀x∈insert a A',π.1 x∉B
    have ca:S=R.biUnion fun y=>
        𝒞.filter fun π:Alt n=>
          (∀u∈insert a U,π.1 u=𝓏 f a y u)∧∀x∈A',π.1 x∉B:=by
      ext π
      simp only [S,R,𝒷,𝒜,𝒥,true_and,
        𝒦,𝓋,𝒳,not_or]
      constructor
      · rintro ⟨hU,hA⟩
        refine ⟨π.1 a,⟨?_,hA a (𝓲 a A')⟩, ?_,fun x hx=>hA x (𝔤 hx)⟩
        · rintro ⟨u,hu,heq⟩
          have :π.1 u=π.1 a:=(hU u hu).trans heq
          exact af (π.1.injective this▸hu)
        · intro u hu
          rcases 𝓆.mp hu with rfl | aa
          · simp
          · have a0:u≠a:=fun h=>af (h▸aa)
            rw [𝓎 a0];exact hU u aa
      · rintro ⟨y,⟨dS,dP⟩,hU,hA⟩
        have ct:π.1 a=y:=by simpa using hU a (𝓲 a U)
        refine ⟨fun u hu=> ?_,fun x hx=> ?_⟩
        · have :=hU u (𝔤 hu)
          have a0:u≠a:=fun h=>af (h▸hu)
          rwa [𝓎 a0] at this
        · rcases 𝓆.mp hx with rfl | dL
          · rwa [ct]
          · exact hA x dL
    have bc: (R:Set (Fin n)).PairwiseDisjoint fun y=>
        𝒞.filter fun π:Alt n=>
          (∀u∈insert a U,π.1 u=𝓏 f a y u)∧∀x∈A',π.1 x∉B:=by
      intro d1 _ d6 _ df
      dsimp only [𝓜]
      rw [𝒹]
      intro π h1 h2
      have e1:π.1 a=d1:=by simpa using (𝒜.mp h1).2.1 a (𝓲 a U)
      have e2:π.1 a=d6:=by simpa using (𝒜.mp h2).2.1 a (𝓲 a U)
      exact df (e1.symm.trans e2)
    have ba:2*S.card=∑y∈R,2* (𝒞.filter fun π:Alt n=>
        (∀u∈insert a U,π.1 u=𝓏 f a y u)∧∀x∈A',π.1 x∉B).card:=by
      rw [ca,𝓥 bc,𝓩]
    rw [ba]
    have cf:∀y∈R,2* (𝒞.filter fun π:Alt n=>
        (∀u∈insert a U,π.1 u=𝓏 f a y u)∧∀x∈A',π.1 x∉B).card=
        ((R.card-1).descFactorial A'.card)* (n-U.card- (A'.card+1)).factorial:=by
      intro y hy
      have aN:y∉U.image f:=fun h=> (𝒦.mp hy).2 (𝒵 B h)
      have dN:y∉B:=fun h=> (𝒦.mp hy).2 (𝒬 (U.image f) h)
      have bW:𝓙 (𝓏 f a y) ((insert a U:Finset (Fin n)):Set (Fin n)):=by
        intro u hu v hv an
        simp only [𝓵,𝓴] at hu hv
        by_cases a0:u=a
        · by_cases ab:v=a
          · exact a0.trans ab.symm
          · have ar:v∈U:=hv.resolve_left ab
            rw [a0,𝔦,𝓎 ab] at an
            exact absurd (an▸𝓀 f ar) aN
        · have aa:u∈U:=hu.resolve_left a0
          by_cases ab:v=a
          · rw [ab,𝔦,𝓎 a0] at an
            exact absurd (an.symm▸𝓀 f aa) aN
          · have ar:v∈U:=hv.resolve_left ab
            rw [𝓎 a0,𝓎 ab] at an
            exact hf aa ar an
      have hrec:=ih (insert a U) bS (by omega) (𝓏 f a y) bW
      have bP: (insert a U).image (𝓏 f a y)=insert y (U.image f):=by
        ext z
        simp only [𝒳,𝓆]
        constructor
        · rintro ⟨u,hu,rfl⟩
          rcases hu with rfl | aa
          · exact Or.inl (by simp)
          · have a0:u≠a:=fun h=>af (h▸aa)
            exact Or.inr ⟨u,aa,by rw [𝓎 a0]⟩
        · intro hz
          rcases hz with rfl | ⟨u,aa,rfl⟩
          · exact ⟨a,Or.inl rfl,by simp⟩
          · have a0:u≠a:=fun h=>af (h▸aa)
            exact ⟨u,Or.inr aa,by rw [𝓎 a0]⟩
      have da:𝒞\ ((insert a U).image (𝓏 f a y)∪B)=R.erase y:=by
        ext z
        simp only [R,bP,𝒦,𝒥,true_and,𝓋,
          𝓆,𝓧,not_or]
        tauto
      rw [hrec,da,𝔊 hy,aS,show n- (U.card+1)-A'.card=n-U.card- (A'.card+1) by omega]
    rw [𝒰 rfl cf,𝒩,smul_eq_mul,aW,←mul_assoc]
    congr 1
    rcases 𝔲 R.card with h0 | cr
    · rw [h0];simp
    · obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero cr.ne'
      rw [hm];simp only [Nat.succ_sub_one,Nat.succ_descFactorial_succ]
private lemma kD (x:Fin n) (I:Finset (Fin n)):
    (extremalFamily x (I:Set (Fin n))).ncard=
      (𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I).card:=by
  rw [←𝔃]
  congr 1;ext π
  simp only [extremalFamily,𝔸,𝔡,𝒜,𝒥,
    true_and,𝔳,𝔪]
  constructor
  · rintro ⟨h1,h2⟩;exact ⟨h1,fun a ha=>h2 ⟨a,ha,rfl⟩⟩
  · rintro ⟨h1,h2⟩;exact ⟨h1,fun _ ⟨a,ha,heq⟩=>heq▸h2 a ha⟩
private lemma eh (hn:4≤n) (x:Fin n) (I:Finset (Fin n))
    (ba:x∉I) (hI:I.card+3≤n):
    μ (𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I)=
      (I.card:ℝ)* (((n-I.card).descFactorial I.card:ℝ)* ((n-1-I.card).factorial:ℝ))/
        (n.factorial:ℝ):=by
  classical
  let F:=𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I
  have an:F=I.biUnion fun y=>
      𝒞.filter fun π:Alt n=> (∀u∈ ({x}:Finset (Fin n)),π.1 u=y)∧∀a∈I,π.1 a∉I:=by
    ext π;simp [F]
  have aa: (I:Set (Fin n)).PairwiseDisjoint fun y=>
      𝒞.filter fun π:Alt n=> (∀u∈ ({x}:Finset (Fin n)),π.1 u=y)∧∀a∈I,π.1 a∉I:=by
    intro aP _ aS _ aW
    dsimp only [𝓜]
    rw [𝒹]
    intro π h1 h2
    have e1:π.1 x=aP:=(𝒜.mp h1).2.1 x (𝓷 x)
    have e2:π.1 x=aS:=(𝒜.mp h2).2.1 x (𝓷 x)
    exact aW (e1.symm.trans e2)
  have af:2*F.card=I.card* ((n-I.card).descFactorial I.card* (n-1-I.card).factorial):=by
    rw [an,𝓥 aa,𝓩]
    have ar:∀y∈I,2* (𝒞.filter fun π:Alt n=>
        (∀u∈ ({x}:Finset (Fin n)),π.1 u=y)∧∀a∈I,π.1 a∉I).card=
        (n-I.card).descFactorial I.card* (n-1-I.card).factorial:=by
      intro y hy
      have hc:=c6 {x} I I (𝓱.mpr ba)
        (by simp;omega) (fun _=>y) (by simp)
      have ab: ({x}:Finset (Fin n)).image (fun _=>y)∪I=I:=by
        ext z;simp only [𝓋,𝒳,𝒿,exists_eq_left]
        exact ⟨fun h=>h.elim (fun e=>e▸hy) id,Or.inr⟩
      rw [ab,𝓍,𝓖,𝓛,𝓚,
        𝔓] at hc
      exact hc
    rw [𝒰 rfl ar,𝒩,smul_eq_mul]
  unfold μ
  have bc:2* (F.card:ℝ)=
      (I.card:ℝ)* (((n-I.card).descFactorial I.card:ℝ)* ((n-1-I.card).factorial:ℝ)):=by
    exact_mod_cast af
  have bP:2* (𝒪 (Alt n):ℝ)=(n.factorial:ℝ):=by
    exact_mod_cast c5 (by omega)
  have aN: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb (by omega)
  have a0: (0:ℝ)< (n.factorial:ℝ):=by exact_mod_cast 𝓇 n
  change (F.card:ℝ)/ (𝒪 (Alt n):ℝ)=_
  rw [div_eq_div_iff aN.ne' a0.ne']
  nlinarith
private lemma cV {m k r:ℕ} (hm:0< m) (bP:4*k+2*r≤ m):
    𝒶 (-4* (k:ℝ)* (r:ℝ)/ (m:ℝ))≤
      ((m-k).descFactorial r:ℝ)/ (m.descFactorial r:ℝ):=by
  have af:∀j,j≤r→
      𝒶 (-4* (k:ℝ)* (j:ℝ)/ (m:ℝ))≤
        ((m-k).descFactorial j:ℝ)/ (m.descFactorial j:ℝ):=by
    intro j hj
    induction j with
    | zero=>simp
    | succ j ih=>
      have bc:j<r:=by omega
      have aS:=ih (by omega)
      rw [𝓌,𝓌,𝓮,𝓮,mul_div_mul_comm]
      have ba: (0:ℝ)< ((m-j:ℕ):ℝ):=by
        have :0< m-j:=by omega
        exact_mod_cast this
      have an:𝒶 (-4* (k:ℝ)/ (m:ℝ))≤ ((m-k-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ):=by
        have ar: ((m-k-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ)=1- (k:ℝ)/ ((m-j:ℕ):ℝ):=by
          have :m-k-j+k=m-j:=by omega
          have hR: ((m-k-j:ℕ):ℝ)+ (k:ℝ)=((m-j:ℕ):ℝ):=by exact_mod_cast this
          field_simp;linarith
        rw [ar]
        have aW: (m:ℝ)/2≤ ((m-j:ℕ):ℝ):=by
          have :m≤2* (m-j):=by omega
          have hR: (m:ℝ)≤2* ((m-j:ℕ):ℝ):=by exact_mod_cast this
          linarith
        have h1:1- (k:ℝ)/ ((m-j:ℕ):ℝ)≥1-2* (k:ℝ)/ (m:ℝ):=by
          have hdiv: (k:ℝ)/ ((m-j:ℕ):ℝ)≤ (k:ℝ)/ ((m:ℝ)/2):=
            div_le_div_of_nonneg_left (𝒸 k) (by positivity) aW
          have : (k:ℝ)/ ((m:ℝ)/2)=2* (k:ℝ)/ (m:ℝ):=by ring
          linarith
        have h2:𝒶 (-4* (k:ℝ)/ (m:ℝ))≤1-2* (k:ℝ)/ (m:ℝ):=by
          have hx:0≤2* (k:ℝ)/ (m:ℝ):=by positivity
          have bS:2* (k:ℝ)/ (m:ℝ)≤1/2:=by
            have :4*k≤ m:=by omega
            have hR:4* (k:ℝ)≤ (m:ℝ):=by exact_mod_cast this
            rw [div_le_iff₀ (by exact_mod_cast hm)];linarith
          have h4:1+4* (k:ℝ)/ (m:ℝ)≤𝒶 (4* (k:ℝ)/ (m:ℝ)):=by
            linarith [𝔅 (4* (k:ℝ)/ (m:ℝ))]
          have hmul:1≤ (1-2* (k:ℝ)/ (m:ℝ))*𝒶 (4* (k:ℝ)/ (m:ℝ)):=by
            have aN:0≤1-2* (k:ℝ)/ (m:ℝ):=by linarith
            have aP:4* (k:ℝ)/ (m:ℝ)=2* (2* (k:ℝ)/ (m:ℝ)):=by ring
            have :1≤ (1-2* (k:ℝ)/ (m:ℝ))* (1+4* (k:ℝ)/ (m:ℝ)):=by rw [aP];nlinarith
            exact this.trans (mul_le_mul_of_nonneg_left h4 aN)
          have ab:0<𝒶 (4* (k:ℝ)/ (m:ℝ)):=𝔑 _
          have a0:𝒶 (-4* (k:ℝ)/ (m:ℝ))=(𝒶 (4* (k:ℝ)/ (m:ℝ)))⁻¹:=by
            rw [←𝔜];congr 1;ring
          rw [a0,inv_le_comm₀ ab (by linarith)]
          exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
        linarith
      have aa:𝒶 (-4* (k:ℝ)* ((j+1:ℕ):ℝ)/ (m:ℝ))=
          𝒶 (-4* (k:ℝ)/ (m:ℝ))*𝒶 (-4* (k:ℝ)* (j:ℝ)/ (m:ℝ)):=by
        rw [←𝔫];congr 1;push_cast;ring
      rw [aa]
      exact mul_le_mul an aS (𝔔 _) (by positivity)
  exact af r le_rfl
private lemma cW {m k r:ℕ} (hm:0< m) (aS:k+r≤ m):
    ((m-k).descFactorial r:ℝ)/ (m.descFactorial r:ℝ)≤
      𝒶 (-(k:ℝ)* (r:ℝ)/ (m:ℝ)):=by
  have ab:∀j,j≤r→
      ((m-k).descFactorial j:ℝ)/ (m.descFactorial j:ℝ)≤
        𝒶 (-(k:ℝ)* (j:ℝ)/ (m:ℝ)):=by
    intro j hj
    induction j with
    | zero=>simp
    | succ j ih=>
      have ar:=ih (by omega)
      rw [𝓌,𝓌,𝓮,𝓮,mul_div_mul_comm]
      have a0: (0:ℝ)< ((m-j:ℕ):ℝ):=by
        have :0< m-j:=by omega
        exact_mod_cast this
      have af: ((m-k-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ)≤𝒶 (-(k:ℝ)/ (m:ℝ)):=by
        have an: ((m-k-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ)=1- (k:ℝ)/ ((m-j:ℕ):ℝ):=by
          have :m-k-j+k=m-j:=by omega
          have hR: ((m-k-j:ℕ):ℝ)+ (k:ℝ)=((m-j:ℕ):ℝ):=by exact_mod_cast this
          field_simp;linarith
        rw [an]
        have aN: ((m-j:ℕ):ℝ)≤ (m:ℝ):=by exact_mod_cast 𝔰 m j
        have hdiv: (k:ℝ)/ (m:ℝ)≤ (k:ℝ)/ ((m-j:ℕ):ℝ):=
          div_le_div_of_nonneg_left (𝒸 k) a0 aN
        have aP:1- (k:ℝ)/ (m:ℝ)≤𝒶 (-(k:ℝ)/ (m:ℝ)):=by
          rw [neg_div]
          linarith [𝔅 (-((k:ℝ)/ (m:ℝ)))]
        linarith
      have aa:𝒶 (-(k:ℝ)* ((j+1:ℕ):ℝ)/ (m:ℝ))=
          𝒶 (-(k:ℝ)/ (m:ℝ))*𝒶 (-(k:ℝ)* (j:ℝ)/ (m:ℝ)):=by
        rw [←𝔫];congr 1;push_cast;ring
      rw [aa]
      exact mul_le_mul af ar (by positivity) (𝔔 _)
  exact ab r le_rfl
private lemma iw (hn:4≤n) (U A B:Finset (Fin n)) (aP:Disjoint U A)
    (aW:U.card+A.card+2≤n) (ar:4* (B.card+U.card)+2*A.card≤n-U.card)
    (f:Fin n→Fin n) (hf:𝓙 f (U:Set (Fin n))):
    𝒶 (-4* ((B.card+U.card:ℕ):ℝ)* (A.card:ℝ)/ ((n-U.card:ℕ):ℝ))*
        μ (𝒞.filter fun π:Alt n=>∀u∈U,π.1 u=f u)≤
      μ (𝒞.filter fun π:Alt n=> (∀u∈U,π.1 u=f u)∧∀a∈A,π.1 a∉B):=by
  classical
  have h1:=c6 U A B aP aW f hf
  have h2:=bI U (by omega) f hf
  have aN:n-U.card- (B.card+U.card)≤ (𝒞\ (U.image f∪B)).card:=by
    rw [𝓍,𝓖,𝓛,𝓚]
    have bP: (U.image f∪B).card≤U.card+B.card:=
      (𝓓 _ _).trans (Nat.add_le_add_right 𝔀 _)
    omega
  have a0: ((n-U.card- (B.card+U.card)).descFactorial A.card)≤
      (𝒞\ (U.image f∪B)).card.descFactorial A.card:=
    dj aN
  have ab: (n-U.card).factorial=(n-U.card).descFactorial A.card* (n-U.card-A.card).factorial:=by
    rw [mul_comm,𝓯 (by omega)]
  have aS:=cV (m:=n-U.card) (k:=B.card+U.card) (r:=A.card)
    (by omega) ar
  have aa: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb (by omega)
  have af: (0:ℝ)< ((n-U.card).descFactorial A.card:ℝ):=by
    exact_mod_cast 𝓪.mpr (by omega)
  have ba:2* ((𝒞.filter fun π:Alt n=> (∀u∈U,π.1 u=f u)∧∀a∈A,π.1 a∉B).card:ℝ)=
      ((𝒞\ (U.image f∪B)).card.descFactorial A.card:ℝ)* ((n-U.card-A.card).factorial:ℝ):=by
    exact_mod_cast h1
  have bc:2* ((𝒞.filter fun π:Alt n=>∀u∈U,π.1 u=f u).card:ℝ)=
      ((n-U.card).descFactorial A.card:ℝ)* ((n-U.card-A.card).factorial:ℝ):=by
    rw [ab] at h2;exact_mod_cast h2
  have an: ((n-U.card- (B.card+U.card)).descFactorial A.card:ℝ)≤
      ((𝒞\ (U.image f∪B)).card.descFactorial A.card:ℝ):=by exact_mod_cast a0
  have hmul:𝒶 (-4* ((B.card+U.card:ℕ):ℝ)* (A.card:ℝ)/ ((n-U.card:ℕ):ℝ))*
      ((n-U.card).descFactorial A.card:ℝ)≤
      ((𝒞\ (U.image f∪B)).card.descFactorial A.card:ℝ):=
    ((le_div_iff₀ af).mp aS).trans an
  unfold μ
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ aa.le
  have h3:=mul_le_mul_of_nonneg_right hmul (𝒸 ((n-U.card-A.card).factorial))
  nlinarith
end Counting
section Setup
private noncomputable def c_avoid:ℝ:=𝒶 (-2200)
private noncomputable def a2:ℝ:=1/100
private noncomputable def a4:ℝ:=8
private noncomputable def a3:ℝ:=c_avoid/1000000
private noncomputable def a6:ℝ:=c_avoid*a3/16
private lemma ak:0<c_avoid:=𝔑 _
private lemma kP:c_avoid≤1:=by
  unfold c_avoid;exact 𝔮.mpr (by norm_num)
private lemma aL:0<a3:=by unfold a3;have :=ak;positivity
private lemma bq:0<a6:=by unfold a6;have :=ak;have :=aL;positivity
private lemma i2 {n:ℕ} (hn:100≤n):
    ∃ (x:Fin n) (I:Finset (Fin n)),x∉I∧
      (1/32:ℝ)/𝒢 (n:ℝ)≤
        μ (𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I):=by
  classical
  let k:=Nat.sqrt (n/2)
  have d6:1≤k:=𝕄.mpr (by omega)
  have df:k^2≤n/2:=by simpa [sq] using Nat.sqrt_le (n/2)
  have da:n/2< (k+1)^2:=by simpa [sq] using Nat.lt_succ_sqrt (n/2)
  have dN:2*k^2≤n:=by omega
  have dc:6*k+4≤n:=by nlinarith
  let x:Fin n:=⟨0,by omega⟩
  let I:Finset (Fin n):=𝒞.filter fun i:Fin n=>1≤ i.val∧i.val≤k
  have af:x∉I:=by simp [x,I]
  have aa:I.card=k:=by
    have ba:I.card=(𝕴 1 k).card:=by
      refine 𝓳 (fun i _=>i.val) ?_ ?_ ?_
      · intro i hi;simp [I] at hi;exact 𝔷.mpr hi
      · intro i _ j _ h;exact Fin.ext h
      · intro m hm
        have ⟨h1,h2⟩:=𝔷.mp hm
        exact ⟨⟨m,by omega⟩,by simp [I,h1,h2],rfl⟩
    rw [ba,Nat.card_Icc];omega
  refine ⟨x,I,af, ?_⟩
  rw [eh (by omega) x I af (by rw [aa];omega),aa]
  have bS:n.factorial=n* ((n-1).descFactorial k* (n-1-k).factorial):=by
    rw [mul_comm ((n-1).descFactorial k),𝓯 (by omega)]
    cases n with
    | zero=>omega
    | succ m=>simp [𝓡]
  rw [bS,𝓮,𝓮]
  have d1: (0:ℝ)< ((n-1-k).factorial:ℝ):=by exact_mod_cast 𝓇 _
  have a0: (0:ℝ)< (n:ℝ):=by positivity
  have aS: (0:ℝ)< ((n-1).descFactorial k:ℝ):=by
    exact_mod_cast 𝓪.mpr (by omega)
  have bW: (k:ℝ)* (((n-k).descFactorial k:ℝ)* ((n-1-k).factorial:ℝ))/
      ((n:ℝ)* (((n-1).descFactorial k:ℝ)* ((n-1-k).factorial:ℝ)))=
      ((k:ℝ)/ (n:ℝ))* (((n-k).descFactorial k:ℝ)/ ((n-1).descFactorial k:ℝ)):=by
    field_simp
  rw [bW]
  have ar: ((n-1-k).descFactorial k:ℝ)≤ ((n-k).descFactorial k:ℝ):=by
    exact_mod_cast dj (by omega)
  have bP:=cV (m:=n-1) (k:=k) (r:=k) (by omega) (by omega)
  have aP:𝒶 (-2.5:ℝ)≤𝒶 (-4* (k:ℝ)* (k:ℝ)/ ((n-1:ℕ):ℝ)):=by
    apply 𝓺.mpr
    have dL: (k:ℝ)* (k:ℝ)≤ (n:ℝ)/2:=by
      have :2* (k*k)≤n:=by nlinarith
      have hR:2* ((k:ℝ)* (k:ℝ))≤ (n:ℝ):=by exact_mod_cast this
      linarith
    have dS: (n:ℝ)* (4/5:ℝ)≤ ((n-1:ℕ):ℝ):=by
      rw [𝓃 (by omega)];simp
      have : (100:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
      linarith
    have hdiv:4* (k:ℝ)* (k:ℝ)/ ((n-1:ℕ):ℝ)≤2.5:=by
      rw [div_le_iff₀ (by exact_mod_cast (show 0<n-1 by omega))]
      nlinarith
    have dP:-4* (k:ℝ)* (k:ℝ)/ ((n-1:ℕ):ℝ)=-(4* (k:ℝ)* (k:ℝ)/ ((n-1:ℕ):ℝ)):=by ring
    linarith
  have an:𝒶 (-2.5:ℝ)≤ ((n-k).descFactorial k:ℝ)/ ((n-1).descFactorial k:ℝ):=
    aP.trans (bP.trans (div_le_div_of_nonneg_right ar aS.le))
  have aN: (1/2:ℝ)*𝒢 (n:ℝ)≤ (k:ℝ):=by
    have cf: (n:ℝ)/2≤ ((k+1:ℕ):ℝ)^2:=by
      have :n≤2* (k+1)^2:=by omega
      have hR: (n:ℝ)≤2* ((k+1:ℕ):ℝ)^2:=by exact_mod_cast this
      linarith
    have h7:7≤k:=𝕄.mpr (by omega)
    have dW: (7:ℝ)≤ (k:ℝ):=by exact_mod_cast h7
    have aW: (n:ℝ)/4≤ (k:ℝ)^2:=by
      push_cast at cf;nlinarith
    have ab:=𝓬 aW
    rw [𝕷 (by positivity),𝓸 (𝒸 k)] at ab
    have :𝒢 (4:ℝ)=2:=by rw [show (4:ℝ)=2^2 by norm_num,𝓸 (by norm_num)]
    rw [this] at ab;linarith
  have h1: (1/32:ℝ)≤ (1/2:ℝ)*𝒶 (-2.5:ℝ):=by
    have ca:𝒶 (1:ℝ)≤3:=le_of_lt (𝕼.trans (by norm_num))
    have ea:𝒶 (5:ℝ)≤243:=by
      rw [show (5:ℝ)=(5:ℕ)* (1:ℝ) by norm_num,𝔵]
      calc (𝒶 1)^5≤ (3:ℝ)^5:=pow_le_pow_left₀ (𝔔 _) ca 5
        _=243:=by norm_num
    have bc:𝒶 (2.5:ℝ)≤16:=by
      have ct: (𝒶 (2.5:ℝ))^2≤16^2:=by
        rw [←𝔵,show (2:ℕ)* (2.5:ℝ)=5 by norm_num]
        linarith
      nlinarith [𝔑 (2.5:ℝ)]
    have hinv: (1/16:ℝ)≤𝒶 (-2.5:ℝ):=by
      rw [𝔜,one_div]
      exact inv_anti₀ (𝔑 _) bc
    linarith
  have cr: (1/2:ℝ)/𝒢 (n:ℝ)≤ (k:ℝ)/ (n:ℝ):=by
    rw [div_le_div_iff₀ (𝓗.mpr a0) a0]
    have ct:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 a0.le
    nlinarith [aN,𝔴 (n:ℝ)]
  calc (1/32:ℝ)/𝒢 (n:ℝ)
      ≤ ((1/2:ℝ)/𝒢 (n:ℝ))*𝒶 (-2.5:ℝ):=by
        rw [div_mul_eq_mul_div];exact div_le_div_of_nonneg_right h1 (𝔴 _)
    _≤ ((k:ℝ)/ (n:ℝ))* (((n-k).descFactorial k:ℝ)/ ((n-1).descFactorial k:ℝ)):=
        mul_le_mul cr an (𝔔 _) (by positivity)
private lemma i0 {n:ℕ} (hn:10≤n) (x:Fin n) (I:Finset (Fin n)):
    μ (𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I)≤ (I.card:ℝ)/ (n:ℝ):=by
  classical
  let F:=𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I
  have a0:F⊆I.biUnion fun y=>𝒞.filter fun π:Alt n=>π.1 x=y:=by
    intro π hπ
    have h1:=(𝒜.mp hπ).2.1
    exact 𝒷.mpr ⟨π.1 x,h1,𝒜.mpr ⟨𝒥 _,rfl⟩⟩
  calc μ F≤μ (I.biUnion fun y=>𝒞.filter fun π:Alt n=>π.1 x=y):=aG a0
    _≤∑y∈I,μ (𝒞.filter fun π:Alt n=>π.1 x=y):=b5 _ _
    _=∑_y∈I,(1/ (n:ℝ)):=𝒰 rfl fun y _=>bk (by omega) x y
    _=(I.card:ℝ)/ (n:ℝ):=by rw [𝒩,nsmul_eq_mul];ring
private lemma g8 {n:ℕ} (hn:10≤n) (x:Fin n) (I:Finset (Fin n))
    (an:x∉I) (hI:2*I.card≤n) (aP:1≤I.card):
    μ (𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I)≤
      ((I.card:ℝ)/ (n:ℝ))*𝒶 (-(((I.card-1:ℕ):ℝ)* (I.card:ℝ))/ (n:ℝ)):=by
  classical
  rw [eh (by omega) x I an (by omega)]
  have a0:n.factorial=n* ((n-1).descFactorial I.card* (n-1-I.card).factorial):=by
    rw [mul_comm ((n-1).descFactorial I.card),𝓯 (by omega)]
    cases n with
    | zero=>omega
    | succ m=>simp [𝓡]
  rw [a0,𝓮,𝓮]
  have ar: (0:ℝ)< ((n-1-I.card).factorial:ℝ):=by exact_mod_cast 𝓇 _
  have aS: (0:ℝ)< (n:ℝ):=by positivity
  have aN: (0:ℝ)< ((n-1).descFactorial I.card:ℝ):=by
    exact_mod_cast 𝓪.mpr (by omega)
  have af: (I.card:ℝ)* (((n-I.card).descFactorial I.card:ℝ)* ((n-1-I.card).factorial:ℝ))/
      ((n:ℝ)* (((n-1).descFactorial I.card:ℝ)* ((n-1-I.card).factorial:ℝ)))=
      ((I.card:ℝ)/ (n:ℝ))* (((n-I.card).descFactorial I.card:ℝ)/ ((n-1).descFactorial I.card:ℝ)):=by
    field_simp
  rw [af]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have heq:n-I.card=(n-1)- (I.card-1):=by omega
  rw [heq]
  have hle:=cW (m:=n-1) (k:=I.card-1) (r:=I.card) (by omega) (by omega)
  refine hle.trans (𝓺.mpr ?_)
  have aa: ((n-1:ℕ):ℝ)≤ (n:ℝ):=by exact_mod_cast 𝔰 n 1
  have ab:0≤ ((I.card-1:ℕ):ℝ)* (I.card:ℝ):=by positivity
  have hdiv: ((I.card-1:ℕ):ℝ)* (I.card:ℝ)/ (n:ℝ)≤
      ((I.card-1:ℕ):ℝ)* (I.card:ℝ)/ ((n-1:ℕ):ℝ):=
    div_le_div_of_nonneg_left ab (by exact_mod_cast (show 0<n-1 by omega)) aa
  have aW:-(((I.card-1:ℕ):ℝ))* (I.card:ℝ)/ ((n-1:ℕ):ℝ)=
      -(((I.card-1:ℕ):ℝ)* (I.card:ℝ)/ ((n-1:ℕ):ℝ)):=by ring
  have ba:-(((I.card-1:ℕ):ℝ)* (I.card:ℝ))/ (n:ℝ)=
      -(((I.card-1:ℕ):ℝ)* (I.card:ℝ)/ (n:ℝ)):=by ring
  linarith
private lemma ig {n:ℕ} (hn:10000≤n) (x:Fin n) (I:Finset (Fin n))
    (an: (1/40:ℝ)/𝒢 (n:ℝ)≤
      μ (𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I)):
    x∉I∧2*a2*𝒢 (n:ℝ)≤ (I.card:ℝ)∧
      (I.card:ℝ)≤ (a4/2)*𝒢 (n:ℝ):=by
  have a0: (0:ℝ)< (n:ℝ):=by positivity
  have aa:0<𝒢 (n:ℝ):=𝓗.mpr a0
  have d1: (100:ℝ)≤𝒢 (n:ℝ):=by
    rw [show (100:ℝ)=𝒢 (10000:ℝ) by rw [show (10000:ℝ)=100^2 by norm_num,𝓸 (by norm_num)]]
    exact 𝓬 (by exact_mod_cast hn)
  have ab:0<μ (𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I):=
    lt_of_lt_of_le (by positivity) an
  have aP:x∉I:=by
    intro hx
    have af: (𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I)= ∅ :=by
      ext π;simp only [𝒜,𝒥,true_and,𝒽,iff_false]
      rintro ⟨h1,h2⟩;exact h2 x hx h1
    rw [af] at ab;simp [μ] at ab
  have ca:2*I.card≤n:=by
    by_contra aN
    have af: (𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I)= ∅ :=by
      ext π;simp only [𝒜,𝒥,true_and,𝒽,iff_false]
      rintro ⟨_,h2⟩
      have aW:Disjoint (I.image π.1) I:=by
        rw [𝒹];intro z hz;obtain ⟨a,ha,rfl⟩:=𝒳.mp hz;exact h2 a ha
      have hsum:=𝔂 aW
      have dc: (I.image π.1).card=I.card:=𝒴 _ π.1.injective
      have hle: (I.image π.1∪I).card≤n:=by
        simpa [𝓚] using 𝔭 (I.image π.1∪I)
      omega
    rw [af] at ab;simp [μ] at ab
  have dN: (1/40:ℝ)*𝒢 (n:ℝ)≤ (I.card:ℝ):=by
    have cr:=i0 (by omega) x I
    have h1: (1/40:ℝ)/𝒢 (n:ℝ)≤ (I.card:ℝ)/ (n:ℝ):=an.trans cr
    rw [div_le_div_iff₀ aa a0] at h1
    have cf:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 a0.le
    nlinarith
  have ar:1≤I.card:=by
    have : (1:ℝ)≤ (I.card:ℝ):=by linarith
    exact_mod_cast this
  have dL: (I.card:ℝ)≤4*𝒢 (n:ℝ):=by
    by_contra aN
    push Not at aN
    have bS:=g8 (by omega) x I aP ca ar
    have hbound: (1/40:ℝ)/𝒢 (n:ℝ)≤
        ((I.card:ℝ)/ (n:ℝ))*𝒶 (-(((I.card-1:ℕ):ℝ)* (I.card:ℝ))/ (n:ℝ)):=
      an.trans bS
    let t:ℝ:=(I.card:ℝ)/𝒢 (n:ℝ)
    have d6:4<t:=by dsimp [t];rw [lt_div_iff₀ aa];linarith
    have bc: ((I.card-1:ℕ):ℝ)=(I.card:ℝ)-1:=by rw [𝓃 ar];simp
    have ct:t^2/2≤ (((I.card-1:ℕ):ℝ)* (I.card:ℝ))/ (n:ℝ):=by
      rw [bc,le_div_iff₀ a0]
      have cf:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 a0.le
      have da:t^2* (n:ℝ)=(I.card:ℝ)^2:=by
        dsimp [t];rw [div_pow,𝓾 a0.le];field_simp
      nlinarith
    have bP:t*𝒶 (-(t^2/2))<1/40:=by
      have hu:0≤t^2/2:=by positivity
      have hsum: (t^2/2)^4/24≤𝒶 (t^2/2):=by
        have h1:=𝕶 hu 5
        have h2: (t^2/2)^4/ (𝔚 4:ℝ)≤
            ∑i∈𝔛 5,(t^2/2)^i/ (𝔚 i:ℝ):=
          𝕗 (f:=fun i=> (t^2/2)^i/ (𝔚 i:ℝ))
            (fun i _=>by positivity) (by decide :4∈𝔛 5)
        norm_num [𝔚] at h2
        linarith
      have df:40*t<𝒶 (t^2/2):=by
        have dP:64<t^3:=by nlinarith
        have dW:40*t< (t^2/2)^4/24:=by
          have : (t^2/2)^4/24=t* (t^3* (t^4/384)):=by ring
          have dS:256<t^4:=by nlinarith
          nlinarith
        linarith
      rw [𝔜]
      have ba:0<𝒶 (t^2/2):=𝔑 _
      rw [show t* (𝒶 (t^2/2))⁻¹=t/𝒶 (t^2/2) by ring,
        div_lt_div_iff₀ ba (by norm_num)]
      linarith
    have bW: ((I.card:ℝ)/ (n:ℝ))*𝒶 (-(((I.card-1:ℕ):ℝ)* (I.card:ℝ))/ (n:ℝ))≤
        (t*𝒶 (-(t^2/2)))/𝒢 (n:ℝ):=by
      have h1: (I.card:ℝ)/ (n:ℝ)=t/𝒢 (n:ℝ):=by
        dsimp [t];rw [div_div,𝓂 a0.le]
      rw [h1,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ aa.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply 𝓺.mpr
      rw [neg_div]
      linarith
    have aS: (1/40:ℝ)/𝒢 (n:ℝ)< (1/40:ℝ)/𝒢 (n:ℝ):=by
      calc (1/40:ℝ)/𝒢 (n:ℝ)
          ≤ (t*𝒶 (-(t^2/2)))/𝒢 (n:ℝ):=hbound.trans bW
        _< (1/40:ℝ)/𝒢 (n:ℝ):=div_lt_div_of_pos_right bP aa
    exact lt_irrefl _ aS
  refine ⟨aP, ?_, ?_⟩
  · unfold a2;linarith
  · unfold a4;linarith
private lemma cP {n:ℕ} (hn:100000≤n) (U A B:Finset (Fin n)) (af:Disjoint U A)
    (hU:U.card≤2) (hA: (A.card:ℝ)≤16*𝒢 (n:ℝ))
    (hB: (B.card:ℝ)≤16*𝒢 (n:ℝ)) (f:Fin n→Fin n) (hf:𝓙 f (U:Set (Fin n))):
    c_avoid*μ (𝒞.filter fun π:Alt n=>∀u∈U,π.1 u=f u)≤
      μ (𝒞.filter fun π:Alt n=> (∀u∈U,π.1 u=f u)∧∀a∈A,π.1 a∉B):=by
  have aN:0<𝒢 (n:ℝ):=𝓗.mpr (by positivity)
  have aP: (300:ℝ)≤𝒢 (n:ℝ):=by
    have : (90000:ℝ)≤ (n:ℝ):=by exact_mod_cast (show 90000≤n by omega)
    calc (300:ℝ)=𝒢 (90000:ℝ):=by
          rw [show (90000:ℝ)=300^2 by norm_num,𝓸 (by norm_num)]
      _≤𝒢 (n:ℝ):=𝓬 this
  have aS:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 (by positivity)
  have aa:4* (B.card+U.card)+2*A.card≤n-U.card:=by
    have hR:4* ((B.card:ℝ)+ (U.card:ℝ))+2* (A.card:ℝ)+ (U.card:ℝ)≤ (n:ℝ):=by
      have a0: (U.card:ℝ)≤2:=by exact_mod_cast hU
      nlinarith
    have hN:4* (B.card+U.card)+2*A.card+U.card≤n:=by exact_mod_cast hR
    omega
  have ar:U.card+A.card+2≤n:=by omega
  have an:=iw (by omega) U A B af ar aa f hf
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (bt _)) an
  unfold c_avoid
  apply 𝓺.mpr
  have aW: (n:ℝ)/2≤ ((n-U.card:ℕ):ℝ):=by
    rw [𝓃 (by omega)]
    have a0: (U.card:ℝ)≤2:=by exact_mod_cast hU
    have bP: (100000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  have bc: ((B.card+U.card:ℕ):ℝ)* (A.card:ℝ)≤260* (n:ℝ):=by
    push_cast
    have a0: (U.card:ℝ)≤2:=by exact_mod_cast hU
    nlinarith
  have ab: (0:ℝ)< ((n-U.card:ℕ):ℝ):=by exact_mod_cast (show 0<n-U.card by omega)
  have hdiv:4* ((B.card+U.card:ℕ):ℝ)* (A.card:ℝ)/ ((n-U.card:ℕ):ℝ)≤2200:=by
    rw [div_le_iff₀ ab]
    nlinarith
  have ba:-4* ((B.card+U.card:ℕ):ℝ)* (A.card:ℝ)/ ((n-U.card:ℕ):ℝ)=
      -(4* ((B.card+U.card:ℕ):ℝ)* (A.card:ℝ)/ ((n-U.card:ℕ):ℝ)):=by ring
  linarith
end Setup
section InsideEdges
private lemma dY {n:ℕ} (W A:Finset (Fin n)) (s:ℕ):
    ((W.powersetCard s).filter fun T=>Disjoint A T).card=(W\A).card.choose s:=by
  have heq: (W.powersetCard s).filter (fun T=>Disjoint A T)=(W\A).powersetCard s:=by
    ext T
    simp only [𝒜,𝓔,𝕕,disjoint_comm]
    tauto
  rw [heq,𝓠]
private lemma cv {a b s:ℕ} (hs:s≤b):
    ((a.choose s:ℕ):ℝ)/ ((b.choose s:ℕ):ℝ)=
      ((a.descFactorial s:ℕ):ℝ)/ ((b.descFactorial s:ℕ):ℝ):=by
  have h1: (s.factorial:ℝ)* (a.choose s:ℝ)=(a.descFactorial s:ℝ):=by
    exact_mod_cast (𝔖 a s).symm
  have h2: (s.factorial:ℝ)* (b.choose s:ℝ)=(b.descFactorial s:ℝ):=by
    exact_mod_cast (𝔖 b s).symm
  have ab: (s.factorial:ℝ)≠0:=by exact_mod_cast (𝓇 s).ne'
  have aa: (b.descFactorial s:ℝ)≠0:=by exact_mod_cast (𝓪.mpr hs).ne'
  have a0: (b.choose s:ℝ)≠0:=by exact_mod_cast (𝔥 hs).ne'
  rw [div_eq_div_iff a0 aa]
  nlinarith
private lemma gQ {m r₁ r₂ q s:ℕ} (hm:0< m)
    (aP:4* (r₁+r₂+s)≤ m) (dP:q≤r₁) (dS:q≤r₂):
    (((m- (r₁+r₂-q)).descFactorial s:ℕ):ℝ)/ ((m.descFactorial s:ℕ):ℝ)≤
      ((((m-r₁).descFactorial s:ℕ):ℝ)/ ((m.descFactorial s:ℕ):ℝ))*
      ((((m-r₂).descFactorial s:ℕ):ℝ)/ ((m.descFactorial s:ℕ):ℝ))*
      𝒶 (4* (s:ℝ)* (q:ℝ)/ (m:ℝ)):=by
  have ba:∀j,j≤ s→
      (((m- (r₁+r₂-q)).descFactorial j:ℕ):ℝ)/ ((m.descFactorial j:ℕ):ℝ)≤
        ((((m-r₁).descFactorial j:ℕ):ℝ)/ ((m.descFactorial j:ℕ):ℝ))*
        ((((m-r₂).descFactorial j:ℕ):ℝ)/ ((m.descFactorial j:ℕ):ℝ))*
        𝒶 (4* (j:ℝ)* (q:ℝ)/ (m:ℝ)):=by
    intro j hj
    induction j with
    | zero=>simp
    | succ j ih=>
      have ca:=ih (by omega)
      rw [𝓌,𝓌,𝓌,𝓌]
      push_cast
      have a0: (0:ℝ)< ((m-j:ℕ):ℝ):=by exact_mod_cast (show 0< m-j by omega)
      have d6: (0:ℝ)< ((m-r₁-j:ℕ):ℝ):=by exact_mod_cast (show 0< m-r₁-j by omega)
      have da: (0:ℝ)< ((m-r₂-j:ℕ):ℝ):=by exact_mod_cast (show 0< m-r₂-j by omega)
      have bc: ((m- (r₁+r₂-q)-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ)≤
          (((m-r₁-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ))*
          (((m-r₂-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ))*
          𝒶 (4* (q:ℝ)/ (m:ℝ)):=by
        have aa: ((m-j:ℕ):ℝ)=(m:ℝ)- (j:ℝ):=by rw [𝓃 (by omega)]
        have ab: ((m-r₁-j:ℕ):ℝ)=(m:ℝ)- (r₁:ℝ)- (j:ℝ):=by
          rw [𝓃 (by omega),𝓃 (by omega)]
        have af: ((m-r₂-j:ℕ):ℝ)=(m:ℝ)- (r₂:ℝ)- (j:ℝ):=by
          rw [𝓃 (by omega),𝓃 (by omega)]
        have an: ((m- (r₁+r₂-q)-j:ℕ):ℝ)=(m:ℝ)- (r₁:ℝ)- (r₂:ℝ)+ (q:ℝ)- (j:ℝ):=by
          rw [𝓃 (by omega),𝓃 (by omega),𝓃 (by omega),Nat.cast_add];ring
        have cf: ((m- (r₁+r₂-q)-j:ℕ):ℝ)* ((m-j:ℕ):ℝ)≤
            ((m-r₁-j:ℕ):ℝ)* ((m-r₂-j:ℕ):ℝ)+ (q:ℝ)* ((m-j:ℕ):ℝ):=by
          rw [aa,ab,af,an]
          have dc: (0:ℝ)≤ (r₁:ℝ)* (r₂:ℝ):=by positivity
          nlinarith
        have ar: ((m:ℝ)/2)* ((m-j:ℕ):ℝ)≤
            ((m-r₁-j:ℕ):ℝ)* ((m-r₂-j:ℕ):ℝ):=by
          rw [aa,ab,af]
          have ct:4* ((r₁:ℝ)+ (r₂:ℝ)+ (s:ℝ))≤ (m:ℝ):=by exact_mod_cast aP
          have df: (j:ℝ)≤ (s:ℝ):=by exact_mod_cast (show j≤ s by omega)
          nlinarith
        have aS: ((m- (r₁+r₂-q)-j:ℕ):ℝ)* ((m-j:ℕ):ℝ)≤
            ((m-r₁-j:ℕ):ℝ)* ((m-r₂-j:ℕ):ℝ)* (1+4* (q:ℝ)/ (m:ℝ)):=by
          have cr: (q:ℝ)* ((m-j:ℕ):ℝ)≤
              ((m-r₁-j:ℕ):ℝ)* ((m-r₂-j:ℕ):ℝ)* (4* (q:ℝ)/ (m:ℝ)):=by
            have aW: (0:ℝ)< (m:ℝ):=by exact_mod_cast hm
            have dN: (0:ℝ)≤ (q:ℝ):=𝒸 q
            have h1: (q:ℝ)* ((m-j:ℕ):ℝ)* (m:ℝ)≤
                ((m-r₁-j:ℕ):ℝ)* ((m-r₂-j:ℕ):ℝ)* (4* (q:ℝ)):=by
              have h2:=mul_le_mul_of_nonneg_right ar (show (0:ℝ)≤4* (q:ℝ) by linarith)
              have h3: (q:ℝ)* ((m-j:ℕ):ℝ)* (m:ℝ)≤ (m:ℝ)/2* ((m-j:ℕ):ℝ)* (4* (q:ℝ)):=by
                have : (m:ℝ)/2* ((m-j:ℕ):ℝ)* (4* (q:ℝ))=2* ((q:ℝ)* ((m-j:ℕ):ℝ)* (m:ℝ)):=by ring
                have dL:0≤ (q:ℝ)* ((m-j:ℕ):ℝ)* (m:ℝ):=by positivity
                linarith
              exact h3.trans h2
            rw [mul_div_assoc',le_div_iff₀ aW];linarith
          linarith
        have bP:1+4* (q:ℝ)/ (m:ℝ)≤𝒶 (4* (q:ℝ)/ (m:ℝ)):=by
          have :=𝔅 (4* (q:ℝ)/ (m:ℝ));linarith
        have d1: ((m- (r₁+r₂-q)-j:ℕ):ℝ)* ((m-j:ℕ):ℝ)≤
            ((m-r₁-j:ℕ):ℝ)* ((m-r₂-j:ℕ):ℝ)*𝒶 (4* (q:ℝ)/ (m:ℝ)):=
          aS.trans (mul_le_mul_of_nonneg_left bP (by positivity))
        rw [div_mul_div_comm,div_mul_eq_mul_div,div_le_div_iff₀ a0 (mul_pos a0 a0)]
        nlinarith
      have aN:𝒶 (4* ((j:ℝ)+1)* (q:ℝ)/ (m:ℝ))=
          𝒶 (4* (j:ℝ)* (q:ℝ)/ (m:ℝ))*𝒶 (4* (q:ℝ)/ (m:ℝ)):=by
        rw [←𝔫];congr 1;ring
      have bS: ((m- (r₁+r₂-q)-j:ℕ):ℝ)* ((m- (r₁+r₂-q)).descFactorial j:ℝ)/
          (((m-j:ℕ):ℝ)* (m.descFactorial j:ℝ))=
          (((m- (r₁+r₂-q)).descFactorial j:ℝ)/ (m.descFactorial j:ℝ))*
          (((m- (r₁+r₂-q)-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ)):=by ring
      have bW: (((m-r₁-j:ℕ):ℝ)* ((m-r₁).descFactorial j:ℝ)/
          (((m-j:ℕ):ℝ)* (m.descFactorial j:ℝ)))*
          (((m-r₂-j:ℕ):ℝ)* ((m-r₂).descFactorial j:ℝ)/
          (((m-j:ℕ):ℝ)* (m.descFactorial j:ℝ)))*
          𝒶 (4* ((j:ℝ)+1)* (q:ℝ)/ (m:ℝ))=
          ((((m-r₁).descFactorial j:ℝ)/ (m.descFactorial j:ℝ))*
           (((m-r₂).descFactorial j:ℝ)/ (m.descFactorial j:ℝ))*
           𝒶 (4* (j:ℝ)* (q:ℝ)/ (m:ℝ)))*
          ((((m-r₁-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ))*
           (((m-r₂-j:ℕ):ℝ)/ ((m-j:ℕ):ℝ))*
           𝒶 (4* (q:ℝ)/ (m:ℝ))):=by
        rw [aN];ring
      rw [bS,bW]
      exact mul_le_mul ca bc (by positivity) (by positivity)
  exact ba s le_rfl
set_option maxHeartbeats 2000000 in
private lemma eg {n:ℕ} (hn:100000000≤n)
    (l4:100/a3≤𝒢 (n:ℝ))
    (x v:Fin n) (J D W:Finset (Fin n)) (s:ℕ)
    (dN:x∉J) (hJ: (J.card:ℝ)≤a4*𝒢 (n:ℝ))
    (hD:D.card≤2) (hW:n-2≤W.card) (hs: (s:ℝ)≤a4*𝒢 (n:ℝ))
    (C:Finset (Alt n)) (bP:∀γ∈C,γ.1 x=v)
    (lv:a3≤ (C.card:ℝ)/ ((𝒞.filter fun γ:Alt n=>γ.1 x=v).card:ℝ)):
    let Ω:=𝒞.filter fun γ:Alt n=>γ.1 x=v
    let Z (T:Finset (Fin n)):ℝ:=((C.filter fun γ=>∀a∈J,γ.1 a∉D∪T).card:ℝ)/ (Ω.card:ℝ)
    (((W.powersetCard s).filter fun T=>Z T≤a6).card:ℝ)/ ((W.powersetCard s).card:ℝ)≤
      (40000:ℝ)/ ((c_avoid*a3)^2* (n:ℝ)^ ((1:ℝ)/4)):=by
  classical
  intro Ω Z
  have lM: (100000000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
  have ba: (0:ℝ)< (n:ℝ)-1:=by linarith
  have ly:0<𝒢 (n:ℝ):=𝓗.mpr (by positivity)
  have hY: (10000:ℝ)≤𝒢 (n:ℝ):=by
    have : (100000000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    calc (10000:ℝ)=𝒢 (100000000:ℝ):=by
          rw [show (100000000:ℝ)=10000^2 by norm_num,𝓸 (by norm_num)]
      _≤𝒢 (n:ℝ):=𝓬 this
  have cf:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 (by positivity)
  have ar: (0:ℝ)< (n:ℝ):=by positivity
  have an: (0:ℝ)< (n:ℝ)^ ((1:ℝ)/4):=𝔗 ar _
  have ea: ((n:ℝ)^ ((1:ℝ)/4))^2=𝒢 (n:ℝ):=by
    rw [𝔱,←𝕹,←𝕺 ar.le];norm_num
  have lz: (100:ℝ)≤ (n:ℝ)^ ((1:ℝ)/4):=by nlinarith [an,ea,hY]
  have aP:s≤W.card:=by
    have h1: (s:ℝ)≤8*𝒢 (n:ℝ):=by unfold a4 at hs;exact hs
    have h2: (s:ℝ)≤ (n:ℝ)-2:=by nlinarith
    have h3:s≤n-2:=by
      have : (s:ℝ)+2≤ (n:ℝ):=by linarith
      have :s+2≤n:=by exact_mod_cast this
      omega
    omega
  have aN: (0:ℝ)< ((W.powersetCard s).card:ℝ):=by
    rw [𝓠];exact_mod_cast 𝔥 aP
  have lu:2*Ω.card=(n-1).factorial:=by
    have h:=bI {x} (by simp;omega) (fun _=>v) (by simp)
    have d1: (𝒞.filter fun π:Alt n=>∀u∈ ({x}:Finset (Fin n)),π.1 u=v)=Ω:=by
      ext π;simp [Ω]
    rw [d1,𝔓] at h;exact h
  have bc: (0:ℝ)< (Ω.card:ℝ):=by
    have :2≤ (n-1).factorial:=by
      calc 2=(2:ℕ).factorial:=by decide
        _≤ (n-1).factorial:=𝔾 (by omega)
    have :0<Ω.card:=by omega
    exact_mod_cast this
  let C':=C.filter fun γ=>∀a∈J,γ.1 a∉D
  have ej:∀T:Finset (Fin n),Z T=
      ((C'.filter fun γ=>Disjoint (J.image γ.1) T).card:ℝ)/ (Ω.card:ℝ):=by
    intro T;dsimp only [Z];congr 3;ext γ
    simp only [C',𝒜,𝓋,not_or,𝒹,𝒳]
    constructor
    · rintro ⟨h1,h2⟩;exact ⟨⟨h1,fun a ha=> (h2 a ha).1⟩,fun z ⟨a,ha,hz⟩=>hz▸ (h2 a ha).2⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,fun a ha=> ⟨h2 a ha,h3 ⟨a,ha,rfl⟩⟩⟩
  have lr:a3-2* (J.card:ℝ)/ ((n:ℝ)-1)≤ (C'.card:ℝ)/ (Ω.card:ℝ):=by
    have hr:C\C'⊆ (J×ˢ D).biUnion fun ad=>
        𝒞.filter fun γ:Alt n=>γ.1 x=v∧γ.1 ad.1=ad.2:=by
      intro γ dP
      obtain ⟨es,ei⟩:=𝒦.mp dP
      simp only [C',𝒜,es,true_and,not_forall,Classical.not_not] at ei
      obtain ⟨a,dL,ld⟩:=ei
      exact 𝒷.mpr ⟨(a,γ.1 a),𝒱.mpr ⟨dL,ld⟩,
        𝒜.mpr ⟨𝒥 _,bP γ es,rfl⟩⟩
    have lq: ((C\C').card:ℝ)/ (Ω.card:ℝ)≤ (D.card:ℝ)* (J.card:ℝ)/ ((n:ℝ)-1):=by
      have hsum: ((C\C').card:ℝ)≤∑ad∈J×ˢ D,
          ((𝒞.filter fun γ:Alt n=>γ.1 x=v∧γ.1 ad.1=ad.2).card:ℝ):=by
        exact_mod_cast (𝒲 hr).trans 𝔩
      have dc:∀ad∈J×ˢ D,((𝒞.filter fun γ:Alt n=>γ.1 x=v∧γ.1 ad.1=ad.2).card:ℝ)≤
          (Ω.card:ℝ)/ ((n:ℝ)-1):=by
        intro ad lf
        obtain ⟨dL,_⟩:=𝒱.mp lf
        have bS:x≠ad.1:=fun e=>dN (e▸dL)
        by_cases ey:v=ad.2
        · have hU: (𝒞.filter fun γ:Alt n=>γ.1 x=v∧γ.1 ad.1=ad.2)= ∅ :=by
            ext γ;simp only [𝒜,𝒥,true_and,𝒽,iff_false]
            rintro ⟨h1,h2⟩;exact bS (γ.1.injective (h1.trans (ey.trans h2.symm)))
          rw [hU];simp;exact div_nonneg bc.le ba.le
        · have h1:=bQ (by omega) bS ey
          have h2:=bk (by omega) x v
          have aS: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb (by omega)
          unfold μ at h1 h2
          change ((𝒞.filter fun γ:Alt n=>γ.1 x=v).card:ℝ)/ (𝒪 (Alt n):ℝ)=1/ (n:ℝ) at h2
          have cr: (Ω.card:ℝ)=(𝒪 (Alt n):ℝ)/ (n:ℝ):=by
            change ((𝒞.filter fun γ:Alt n=>γ.1 x=v).card:ℝ)=_
            rw [eq_div_iff ar.ne'];linarith [(div_eq_div_iff aS.ne' ar.ne').mp h2]
          have bW: ((𝒞.filter fun γ:Alt n=>γ.1 x=v∧γ.1 ad.1=ad.2).card:ℝ)=
              (𝒪 (Alt n):ℝ)/ ((n:ℝ)* ((n:ℝ)-1)):=by
            rw [eq_div_iff (mul_pos ar ba).ne']
            have :=(div_eq_div_iff aS.ne' (mul_pos ar ba).ne').mp h1
            linarith
          rw [bW,cr,div_div]
      calc ((C\C').card:ℝ)/ (Ω.card:ℝ)
          ≤ (∑_ad∈J×ˢ D,((Ω.card:ℝ)/ ((n:ℝ)-1)))/ (Ω.card:ℝ):=
            div_le_div_of_nonneg_right (hsum.trans (𝒯 dc)) bc.le
        _=((J×ˢ D).card:ℝ)/ ((n:ℝ)-1):=by
            rw [𝒩,nsmul_eq_mul];field_simp
        _=(D.card:ℝ)* (J.card:ℝ)/ ((n:ℝ)-1):=by
            rw [𝓘,𝓮,mul_comm]
    have hX: (C.card:ℝ)=(C'.card:ℝ)+ ((C\C').card:ℝ):=by
      have df:C'⊆C:=𝓁 _ _
      have :=𝕯 df
      have hR: ((C\C').card:ℝ)+ (C'.card:ℝ)=(C.card:ℝ):=by exact_mod_cast this
      linarith
    have kZ: (D.card:ℝ)≤2:=by exact_mod_cast hD
    have h1: (D.card:ℝ)* (J.card:ℝ)/ ((n:ℝ)-1)≤2* (J.card:ℝ)/ ((n:ℝ)-1):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right kZ (𝒸 _)) (by linarith)
    have h2: (C.card:ℝ)/ (Ω.card:ℝ)=(C'.card:ℝ)/ (Ω.card:ℝ)+ ((C\C').card:ℝ)/ (Ω.card:ℝ):=by
      rw [←add_div,hX]
    linarith
  let P:=W.powersetCard s
  let a0 (A:Finset (Fin n)):ℝ:=((W\A).card.choose s:ℝ)/ (P.card:ℝ)
  have dW: (∑T∈P,Z T)/ (P.card:ℝ)=(∑γ∈C',a0 (J.image γ.1))/ (Ω.card:ℝ):=by
    have da:∑T∈P,((C'.filter fun γ=>Disjoint (J.image γ.1) T).card:ℝ)=
        ∑γ∈C',((W\J.image γ.1).card.choose s:ℝ):=by
      simp_rw [𝓹,𝓭]
      rw [𝓉]
      refine 𝒰 rfl fun γ _=> ?_
      rw [←𝓭,←𝓹,dY]
    simp_rw [ej,←𝓢,da,a0,←𝓢]
    rw [div_div,div_div,mul_comm (Ω.card:ℝ) (P.card:ℝ)]
  have h0:∀γ∈C',c_avoid≤a0 (J.image γ.1):=by
    intro γ _
    dsimp only [a0,P]
    rw [𝓠,cv aP]
    have ih: (J.image γ.1∩W).card≤J.card:=
      (𝒲 𝓐).trans 𝔀
    have eB:W.card-J.card≤ (W\J.image γ.1).card:=by
      have h1:=𝒻 W (J.image γ.1)
      have h2: (W∩J.image γ.1).card≤J.card:=by
        rw [𝓽];exact ih
      omega
    have kW: ((W.card-J.card).descFactorial s:ℝ)≤ ((W\J.image γ.1).card.descFactorial s:ℝ):=by
      exact_mod_cast dj eB
    have ec:4*J.card+2*s≤W.card:=by
      have hR:4* (J.card:ℝ)+2* (s:ℝ)+2≤ (n:ℝ):=by
        unfold a4 at hJ hs;nlinarith
      have :4*J.card+2*s+2≤n:=by exact_mod_cast hR
      omega
    have l6:=cV (m:=W.card) (k:=J.card) (r:=s) (by omega) ec
    have hE: (0:ℝ)< (W.card.descFactorial s:ℝ):=by
      exact_mod_cast 𝓪.mpr aP
    refine le_trans ?_ (l6.trans (div_le_div_of_nonneg_right kW hE.le))
    unfold c_avoid
    apply 𝓺.mpr
    have iv: (n:ℝ)/2≤ (W.card:ℝ):=by
      have :n≤2*W.card:=by omega
      have hR: (n:ℝ)≤2* (W.card:ℝ):=by exact_mod_cast this
      linarith
    have ca: (0:ℝ)< (W.card:ℝ):=by linarith
    have lF: (J.card:ℝ)* (s:ℝ)≤64* (n:ℝ):=by
      unfold a4 at hJ hs;nlinarith
    have hdiv:4* (J.card:ℝ)* (s:ℝ)/ (W.card:ℝ)≤2200:=by
      rw [div_le_iff₀ ca];nlinarith
    have lE:-4* (J.card:ℝ)* (s:ℝ)/ (W.card:ℝ)=-(4* (J.card:ℝ)* (s:ℝ)/ (W.card:ℝ)):=by ring
    linarith
  let EZ:ℝ:=(∑T∈P,Z T)/ (P.card:ℝ)
  have hN:c_avoid*a3/2≤EZ:=by
    have h1:c_avoid* ((C'.card:ℝ)/ (Ω.card:ℝ))≤EZ:=by
      dsimp only [EZ];rw [dW,mul_div_assoc']
      apply div_le_div_of_nonneg_right _ bc.le
      calc c_avoid* (C'.card:ℝ)=∑_γ∈C',c_avoid:=by rw [𝒩,nsmul_eq_mul,mul_comm]
        _≤∑γ∈C',a0 (J.image γ.1):=𝒯 h0
    have h2:a3/2≤ (C'.card:ℝ)/ (Ω.card:ℝ):=by
      have ec:2* (J.card:ℝ)/ ((n:ℝ)-1)≤a3/2:=by
        have ek: (n:ℝ)/2≤ (n:ℝ)-1:=by linarith
        have h1:2* (J.card:ℝ)≤16*𝒢 (n:ℝ):=by unfold a4 at hJ;linarith
        have h2:100≤a3*𝒢 (n:ℝ):=by
          have :=(div_le_iff₀ aL).mp l4;linarith
        rw [div_le_iff₀ ba]
        nlinarith [cf,aL]
      linarith
    have :=mul_le_mul_of_nonneg_left h2 ak.le
    linarith
  have hu: (∑T∈P,(Z T)^2)/ (P.card:ℝ)=
      (∑γ₁∈C',∑γ₂∈C',a0 (J.image γ₁.1∪J.image γ₂.1))/ ((Ω.card:ℝ)^2):=by
    have da:∑T∈P,(((C'.filter fun γ=>Disjoint (J.image γ.1) T).card:ℝ)^2)=
        ∑γ₁∈C',∑γ₂∈C',((W\ (J.image γ₁.1∪J.image γ₂.1)).card.choose s:ℝ):=by
      have ht:∀T∈P,(((C'.filter fun γ=>Disjoint (J.image γ.1) T).card:ℝ)^2)=
          ∑γ₁∈C',∑γ₂∈C',if Disjoint (J.image γ₁.1∪J.image γ₂.1) T then (1:ℝ) else 0:=by
        intro T _
        rw [sq,𝓹,𝓭,𝔶]
        refine 𝒰 rfl fun γ₁ _=> ?_
        rw [𝓩]
        refine 𝒰 rfl fun γ₂ _=> ?_
        by_cases h1:Disjoint (J.image γ₁.1) T<;>by_cases h2:Disjoint (J.image γ₂.1) T<;>
          simp [𝕧,h1,h2]
      rw [𝒰 rfl ht,𝓉]
      refine 𝒰 rfl fun γ₁ _=> ?_
      rw [𝓉]
      refine 𝒰 rfl fun γ₂ _=> ?_
      rw [←𝓅,𝒩,nsmul_eq_mul,mul_one]
      exact_mod_cast dY W (J.image γ₁.1∪J.image γ₂.1) s
    simp_rw [ej,div_pow,←𝓢,da,a0,←𝓢]
    rw [div_div,div_div,mul_comm ((Ω.card:ℝ)^2) (P.card:ℝ)]
  have fw: (∑γ₁∈Ω,∑γ₂∈Ω,(((J.image γ₁.1)∩ (J.image γ₂.1)).card:ℝ))≤
      ((J.card:ℝ)^2/ ((n:ℝ)-1))* ((Ω.card:ℝ)^2):=by
    have eA:∀γ₁ γ₂:Alt n,(((J.image γ₁.1)∩ (J.image γ₂.1)).card:ℝ)=
        ∑a∈J,∑b∈J,if γ₁.1 a=γ₂.1 b then (1:ℝ) else 0:=by
      intro γ₁ γ₂
      have l5: ((J.image γ₁.1)∩ (J.image γ₂.1)).card=
          ((J×ˢ J).filter fun ab=>γ₁.1 ab.1=γ₂.1 ab.2).card:=by
        refine 𝓳 (fun z hz=> (γ₁.1.symm z,γ₂.1.symm z)) ?_ ?_ ?_
        · intro z hz
          obtain ⟨h1,h2⟩:=𝓦.mp hz
          obtain ⟨a,ha,rfl⟩:=𝒳.mp h1
          obtain ⟨b,hb,heq⟩:=𝒳.mp h2
          refine 𝒜.mpr ⟨𝒱.mpr ⟨?_, ?_⟩, ?_⟩
          · simpa using ha
          · rw [←heq];simpa using hb
          · simp
        · intro lH _ lI _ h;exact γ₁.1.symm.injective (congrArg Prod.fst h)
        · intro ab hab
          obtain ⟨l2,heq⟩:=𝒜.mp hab
          obtain ⟨ha,hb⟩:=𝒱.mp l2
          exact ⟨γ₁.1 ab.1,𝓦.mpr ⟨𝓀 _ ha,
            heq▸𝓀 _ hb⟩,Prod.ext (by simp) (by rw [heq];simp)⟩
      rw [l5,𝓹,𝔈,𝓭]
      refine 𝒰 rfl fun a _=>by rw [𝓭];refine 𝒰 rfl fun b _=>by split_ifs <;>simp
    simp_rw [eA]
    have hZ:∑a∈J,∑γ₁∈Ω,∑γ₂∈Ω,∑b∈J,(if γ₁.1 a=γ₂.1 b then (1:ℝ) else 0)=
        ∑a∈J,∑b∈J,∑γ₁∈Ω,((Ω.filter fun γ₂=>γ₂.1 b=γ₁.1 a).card:ℝ):=by
      refine 𝒰 rfl fun a _=> ?_
      rw [𝓉]
      have h1:∀γ₂∈Ω,∑γ₁∈Ω,∑b∈J,(if γ₁.1 a=γ₂.1 b then (1:ℝ) else 0)=
          ∑b∈J,∑γ₁∈Ω,(if γ₁.1 a=γ₂.1 b then (1:ℝ) else 0):=fun _ _=>𝓉
      rw [𝒰 rfl h1,𝓉]
      refine 𝒰 rfl fun b _=> ?_
      rw [𝓉]
      refine 𝒰 rfl fun γ₁ _=> ?_
      rw [𝓹,𝓭]
      refine 𝒰 rfl fun γ₂ _=>by by_cases h:γ₁.1 a=γ₂.1 b<;>simp [h,eq_comm]
    have l1:∑γ₁∈Ω,∑γ₂∈Ω,∑a∈J,∑b∈J,(if γ₁.1 a=γ₂.1 b then (1:ℝ) else 0)=
        ∑a∈J,∑b∈J,∑γ₁∈Ω,((Ω.filter fun γ₂=>γ₂.1 b=γ₁.1 a).card:ℝ):=by
      calc ∑γ₁∈Ω,∑γ₂∈Ω,∑a∈J,∑b∈J,(if γ₁.1 a=γ₂.1 b then (1:ℝ) else 0)
          =∑γ₁∈Ω,∑a∈J,∑γ₂∈Ω,∑b∈J,(if γ₁.1 a=γ₂.1 b then (1:ℝ) else 0):=
              𝒰 rfl fun _ _=>𝓉
        _=∑a∈J,∑γ₁∈Ω,∑γ₂∈Ω,∑b∈J,(if γ₁.1 a=γ₂.1 b then (1:ℝ) else 0):=𝓉
        _=_:=hZ
    rw [l1]
    have hV:∀a∈J,∀b∈J,∀γ₁∈Ω,
        ((Ω.filter fun γ₂=>γ₂.1 b=γ₁.1 a).card:ℝ)≤ (Ω.card:ℝ)/ ((n:ℝ)-1):=by
      intro a ha b hb γ₁ ct
      have bS:x≠a:=fun e=>dN (e▸ha)
      have lg:x≠b:=fun e=>dN (e▸hb)
      have hM:γ₁.1 x=v:=(𝒜.mp ct).2
      have kX:v≠γ₁.1 a:=fun e=>bS (γ₁.1.injective (hM.trans e))
      have d1:Ω.filter (fun γ₂=>γ₂.1 b=γ₁.1 a)=
          𝒞.filter (fun γ₂:Alt n=>γ₂.1 x=v∧γ₂.1 b=γ₁.1 a):=by
        ext γ₂;simp [Ω]
      rw [d1]
      have h1:=bQ (by omega) lg kX
      have h2:=bk (by omega) x v
      have aS: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb (by omega)
      unfold μ at h1 h2
      have cr: (Ω.card:ℝ)=(𝒪 (Alt n):ℝ)/ (n:ℝ):=by
        change ((𝒞.filter fun γ:Alt n=>γ.1 x=v).card:ℝ)=_
        rw [eq_div_iff ar.ne'];linarith [(div_eq_div_iff aS.ne' ar.ne').mp h2]
      have bW: ((𝒞.filter fun γ:Alt n=>γ.1 x=v∧γ.1 b=γ₁.1 a).card:ℝ)=
          (𝒪 (Alt n):ℝ)/ ((n:ℝ)* ((n:ℝ)-1)):=by
        rw [eq_div_iff (by positivity)]
        have ek: (0:ℝ)< (n:ℝ)-1:=by linarith
        linarith [(div_eq_div_iff aS.ne' (mul_pos ar ek).ne').mp h1]
      rw [bW,cr,div_div]
    calc ∑a∈J,∑b∈J,∑γ₁∈Ω,((Ω.filter fun γ₂=>γ₂.1 b=γ₁.1 a).card:ℝ)
        ≤∑_a∈J,∑_b∈J,∑_γ₁∈Ω,((Ω.card:ℝ)/ ((n:ℝ)-1)):=
          𝒯 fun a ha=>𝒯 fun b hb=>𝒯 fun γ₁ ct=>
            hV a ha b hb γ₁ ct
      _=((J.card:ℝ)^2/ ((n:ℝ)-1))* ((Ω.card:ℝ)^2):=by
          simp only [𝒩,nsmul_eq_mul];ring
  have lx: (∑T∈P,(Z T)^2)/ (P.card:ℝ)≤
      EZ^2+ (300:ℝ)/ (n:ℝ)^ ((1:ℝ)/4):=by
    rw [hu]
    let Q:=(C'×ˢ C').filter fun g=> (n:ℝ)^ ((1:ℝ)/4)< (((J.image g.1.1)∩ (J.image g.2.1)).card:ℝ)
    have h7: (Q.card:ℝ)/ ((Ω.card:ℝ)^2)≤ (100:ℝ)/ (n:ℝ)^ ((1:ℝ)/4):=by
      have hS: (Q.card:ℝ)* (n:ℝ)^ ((1:ℝ)/4)≤
          ∑γ₁∈Ω,∑γ₂∈Ω,(((J.image γ₁.1)∩ (J.image γ₂.1)).card:ℝ):=by
        have hK:Q⊆Ω×ˢ Ω:=fun g hg=>by
          have lj:=(𝒜.mp hg).1
          obtain ⟨h1,h2⟩:=𝒱.mp lj
          exact 𝒱.mpr ⟨𝒜.mpr ⟨𝒥 _,bP _ (𝒜.mp h1).1⟩,
            𝒜.mpr ⟨𝒥 _,bP _ (𝒜.mp h2).1⟩⟩
        calc (Q.card:ℝ)* (n:ℝ)^ ((1:ℝ)/4)
            =∑_g∈Q,(n:ℝ)^ ((1:ℝ)/4):=by rw [𝒩,nsmul_eq_mul]
          _≤∑g∈Q,(((J.image g.1.1)∩ (J.image g.2.1)).card:ℝ):=
              𝒯 fun g hg=> (𝒜.mp hg).2.le
          _≤∑g∈Ω×ˢ Ω,(((J.image g.1.1)∩ (J.image g.2.1)).card:ℝ):=
              𝓣 hK fun _ _ _=>𝒸 _
          _=∑γ₁∈Ω,∑γ₂∈Ω,(((J.image γ₁.1)∩ (J.image γ₂.1)).card:ℝ):=𝔈 ..
      have l7:=hS.trans fw
      have lb: (J.card:ℝ)^2/ ((n:ℝ)-1)≤100:=by
        rw [div_le_iff₀ (by linarith)]
        have : (J.card:ℝ)≤8*𝒢 (n:ℝ):=by unfold a4 at hJ;exact hJ
        have : (100000000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
        nlinarith [cf]
      have lD: (Q.card:ℝ)* (n:ℝ)^ ((1:ℝ)/4)≤100* ((Ω.card:ℝ)^2):=
        l7.trans (mul_le_mul_of_nonneg_right lb (by positivity))
      rw [div_le_div_iff₀ (by positivity) an]
      linarith
    have h4:∀γ₁∈C',∀γ₂∈C',
        (((J.image γ₁.1)∩ (J.image γ₂.1)).card:ℝ)≤ (n:ℝ)^ ((1:ℝ)/4)→
        a0 (J.image γ₁.1∪J.image γ₂.1)≤
          (1+200/ (n:ℝ)^ ((1:ℝ)/4))* (a0 (J.image γ₁.1)*a0 (J.image γ₂.1)):=by
      intro γ₁ _ γ₂ _ d6
      let aa:=J.image γ₁.1∩W
      let af:=J.image γ₂.1∩W
      have hl:aa.card≤J.card:=(𝒲 𝓐).trans 𝔀
      have ho:af.card≤J.card:=(𝒲 𝓐).trans 𝔀
      have hF: (aa∩af).card≤ ((J.image γ₁.1)∩ (J.image γ₂.1)).card:=
        𝒲 (𝕣 𝓐 𝓐)
      have h8: (W\J.image γ₁.1).card=W.card-aa.card:=by
        have h:=𝒻 W (J.image γ₁.1)
        have kc: (W∩J.image γ₁.1).card=aa.card:=by rw [𝓽]
        omega
      have h9: (W\J.image γ₂.1).card=W.card-af.card:=by
        have h:=𝒻 W (J.image γ₂.1)
        have kc: (W∩J.image γ₂.1).card=af.card:=by rw [𝓽]
        omega
      have eC: (W\ (J.image γ₁.1∪J.image γ₂.1)).card=W.card- (aa.card+af.card- (aa∩af).card):=by
        have h:=𝒻 W (J.image γ₁.1∪J.image γ₂.1)
        have ln:W∩ (J.image γ₁.1∪J.image γ₂.1)=aa∪af:=by
          ext z;simp only [aa,af,𝓦,𝓋];tauto
        have lL:=𝕮 aa af
        rw [ln] at h;omega
      dsimp only [a0,P]
      rw [𝓠,cv aP,
        cv aP,cv aP,
        h8,h9,eC]
      have hH:4* (aa.card+af.card+s)≤W.card:=by
        have hR:4* ((aa.card:ℝ)+ (af.card:ℝ)+ (s:ℝ))+2≤ (n:ℝ):=by
          have h1: (aa.card:ℝ)≤ (J.card:ℝ):=by exact_mod_cast hl
          have h2: (af.card:ℝ)≤ (J.card:ℝ):=by exact_mod_cast ho
          unfold a4 at hJ hs;nlinarith
        have :4* (aa.card+af.card+s)+2≤n:=by exact_mod_cast hR
        omega
      have lh:=gQ (m:=W.card) (r₁:=aa.card) (r₂:=af.card)
        (q:=(aa∩af).card) (s:=s) (by omega) hH
        (𝒲 𝓐) (𝒲 𝕢)
      have hB:𝒶 (4* (s:ℝ)* ((aa∩af).card:ℝ)/ (W.card:ℝ))≤
          1+200/ (n:ℝ)^ ((1:ℝ)/4):=by
        have l3:4* (s:ℝ)* ((aa∩af).card:ℝ)/ (W.card:ℝ)≤64/ (n:ℝ)^ ((1:ℝ)/4):=by
          have iv: (n:ℝ)/2≤ (W.card:ℝ):=by
            have :n≤2*W.card:=by omega
            have hR: (n:ℝ)≤2* (W.card:ℝ):=by exact_mod_cast this
            linarith
          have ca: (0:ℝ)< (W.card:ℝ):=by linarith
          have lk: ((aa∩af).card:ℝ)≤ (n:ℝ)^ ((1:ℝ)/4):=
            (𝕆.mpr hF).trans d6
          have ll: (s:ℝ)≤8*𝒢 (n:ℝ):=by unfold a4 at hs;exact hs
          rw [div_le_div_iff₀ ca an]
          have hmul: (n:ℝ)^ ((1:ℝ)/4)* (n:ℝ)^ ((1:ℝ)/4)=𝒢 (n:ℝ):=by
            rw [←sq,ea]
          have lA:4* (s:ℝ)* ((aa∩af).card:ℝ)* (n:ℝ)^ ((1:ℝ)/4)≤
              4* (8*𝒢 (n:ℝ))* (n:ℝ)^ ((1:ℝ)/4)* (n:ℝ)^ ((1:ℝ)/4):=by
            have :0≤4* (s:ℝ):=by positivity
            have h1:=mul_le_mul_of_nonneg_left lk this
            have h2:=mul_le_mul_of_nonneg_right ll (show (0:ℝ)≤4* (n:ℝ)^ ((1:ℝ)/4) by positivity)
            nlinarith [an]
          have lB:4* (8*𝒢 (n:ℝ))* (n:ℝ)^ ((1:ℝ)/4)* (n:ℝ)^ ((1:ℝ)/4)=
              32* (n:ℝ):=by
            calc _=32* (𝒢 (n:ℝ)* ((n:ℝ)^ ((1:ℝ)/4)* (n:ℝ)^ ((1:ℝ)/4))):=by ring
              _=32* (𝒢 (n:ℝ)*𝒢 (n:ℝ)):=by rw [hmul]
              _=32* (n:ℝ):=by rw [cf]
          nlinarith
        have la:𝒶 (64/ (n:ℝ)^ ((1:ℝ)/4))≤1+200/ (n:ℝ)^ ((1:ℝ)/4):=by
          have hx:64/ (n:ℝ)^ ((1:ℝ)/4)≤2/3:=by
            rw [div_le_div_iff₀ an (by norm_num)];linarith
          have h1:1-64/ (n:ℝ)^ ((1:ℝ)/4)≤𝒶 (-(64/ (n:ℝ)^ ((1:ℝ)/4))):=by
            have :=𝔅 (-(64/ (n:ℝ)^ ((1:ℝ)/4)));linarith
          rw [𝔜] at h1
          have eb:0<1-64/ (n:ℝ)^ ((1:ℝ)/4):=by linarith
          have hinv:𝒶 (64/ (n:ℝ)^ ((1:ℝ)/4))≤ (1-64/ (n:ℝ)^ ((1:ℝ)/4))⁻¹:=by
            rw [←inv_inv (𝒶 _)]
            exact inv_anti₀ eb h1
          have eD: (1-64/ (n:ℝ)^ ((1:ℝ)/4))⁻¹≤1+200/ (n:ℝ)^ ((1:ℝ)/4):=by
            rw [inv_le_iff_one_le_mul₀ eb]
            have kY:200/ (n:ℝ)^ ((1:ℝ)/4)=(25/8:ℝ)* (64/ (n:ℝ)^ ((1:ℝ)/4)):=by ring
            rw [kY]
            nlinarith [div_nonneg (by norm_num : (0:ℝ)≤64) an.le]
          exact hinv.trans eD
        exact (𝓺.mpr l3).trans la
      calc _≤_:=lh
        _≤_:=by
          rw [mul_comm (1+200/ (n:ℝ)^ ((1:ℝ)/4))]
          exact mul_le_mul_of_nonneg_left hB (by positivity)
    have h5: (∑γ₁∈C',∑γ₂∈C',a0 (J.image γ₁.1∪J.image γ₂.1))≤
        (1+200/ (n:ℝ)^ ((1:ℝ)/4))* (∑γ₁∈C',a0 (J.image γ₁.1))^2+ (Q.card:ℝ):=by
      rw [←𝕒]
      have dc:∀g∈C'×ˢ C',a0 (J.image g.1.1∪J.image g.2.1)≤
          (1+200/ (n:ℝ)^ ((1:ℝ)/4))* (a0 (J.image g.1.1)*a0 (J.image g.2.1))+
          (if g∈Q then (1:ℝ) else 0):=by
        intro g hg
        obtain ⟨h1,h2⟩:=𝒱.mp hg
        by_cases hq:g∈Q
        · rw [if_pos hq]
          have lO:a0 (J.image g.1.1∪J.image g.2.1)≤1:=by
            dsimp only [a0,P]
            rw [div_le_one aN,𝓠]
            exact_mod_cast Nat.choose_le_choose s (𝒲 𝕘)
          have lN:0≤ (1+200/ (n:ℝ)^ ((1:ℝ)/4))* (a0 (J.image g.1.1)*a0 (J.image g.2.1)):=by
            dsimp only [a0];positivity
          linarith
        · rw [if_neg hq,add_zero]
          have d6: (((J.image g.1.1)∩ (J.image g.2.1)).card:ℝ)≤ (n:ℝ)^ ((1:ℝ)/4):=by
            simp only [Q,𝒜,hg,true_and,not_lt] at hq;exact hq
          exact h4 g.1 h1 g.2 h2 d6
      calc ∑g∈C'×ˢ C',a0 (J.image g.1.1∪J.image g.2.1)
          ≤∑g∈C'×ˢ C',((1+200/ (n:ℝ)^ ((1:ℝ)/4))* (a0 (J.image g.1.1)*a0 (J.image g.2.1))+
              if g∈Q then (1:ℝ) else 0):=𝒯 dc
        _=(1+200/ (n:ℝ)^ ((1:ℝ)/4))* (∑γ₁∈C',a0 (J.image γ₁.1))^2+ (Q.card:ℝ):=by
            rw [𝔨,←𝓩,𝔈,sq,𝔶]
            congr 1
            · congr 1;refine 𝒰 rfl fun γ₁ _=>by dsimp only;rw [←𝓩]
            · rw [←𝓅,𝓶,𝓿.mpr (𝓁 _ _),
                𝒩,nsmul_eq_mul,mul_one]
    have dS:EZ≤1:=by
      dsimp only [EZ]
      rw [div_le_one aN]
      calc ∑T∈P,Z T≤∑_T∈P,(1:ℝ):=𝒯 fun T _=>by
              dsimp only [Z]
              rw [div_le_one bc]
              have df:C.filter (fun γ=>∀a∈J,γ.1 a∉D∪T)⊆Ω:=fun γ dP=>
                𝒜.mpr ⟨𝒥 _,bP γ (𝒜.mp dP).1⟩
              exact_mod_cast 𝒲 df
        _=(P.card:ℝ):=by simp
    have h6: ((∑γ₁∈C',a0 (J.image γ₁.1))^2)/ ((Ω.card:ℝ)^2)=EZ^2:=by
      dsimp only [EZ];rw [dW,div_pow]
    have hh: (0:ℝ)≤ (Ω.card:ℝ)^2:=sq_nonneg _
    calc (∑γ₁∈C',∑γ₂∈C',a0 (J.image γ₁.1∪J.image γ₂.1))/ ((Ω.card:ℝ)^2)
        ≤ ((1+200/ (n:ℝ)^ ((1:ℝ)/4))* (∑γ₁∈C',a0 (J.image γ₁.1))^2+ (Q.card:ℝ))/ ((Ω.card:ℝ)^2):=
          div_le_div_of_nonneg_right h5 hh
      _=(1+200/ (n:ℝ)^ ((1:ℝ)/4))*EZ^2+ (Q.card:ℝ)/ ((Ω.card:ℝ)^2):=by
          rw [add_div,mul_div_assoc,h6]
      _≤EZ^2+200/ (n:ℝ)^ ((1:ℝ)/4)+100/ (n:ℝ)^ ((1:ℝ)/4):=by
          have l0:0≤EZ:=by
            dsimp only [EZ];exact div_nonneg (𝕓 fun _ _=>by dsimp only [Z];positivity) aN.le
          have l8:EZ^2≤1:=by
            calc EZ^2=EZ*EZ:=sq EZ
              _≤1*1:=mul_le_mul dS dS l0 zero_le_one
              _=1:=one_mul 1
          have h1: (200/ (n:ℝ)^ ((1:ℝ)/4))*EZ^2≤200/ (n:ℝ)^ ((1:ℝ)/4):=
            mul_le_of_le_one_right (div_nonneg (by norm_num) an.le) l8
          have h3: (1+200/ (n:ℝ)^ ((1:ℝ)/4))*EZ^2=
              EZ^2+ (200/ (n:ℝ)^ ((1:ℝ)/4))*EZ^2:=by
            rw [add_mul,one_mul]
          rw [h3]
          exact add_le_add (add_le_add le_rfl h1) h7
      _=EZ^2+300/ (n:ℝ)^ ((1:ℝ)/4):=by
          rw [add_assoc,←add_div];norm_num
  let aW:=P.filter fun T=>Z T≤a6
  have lC:c_avoid*a3/4≤EZ-a6:=by
    unfold a6
    have lK:0<c_avoid*a3:=mul_pos ak aL
    linarith [hN]
  have l9: (∑T∈P,(Z T-EZ)^2)/ (P.card:ℝ)≤ (300:ℝ)/ (n:ℝ)^ ((1:ℝ)/4):=by
    have hC:∑T∈P,(Z T-EZ)^2=(∑T∈P,(Z T)^2)- (P.card:ℝ)*EZ^2:=by
      have h1:∑T∈P,(Z T-EZ)^2=∑T∈P,((Z T)^2-2*EZ*Z T+EZ^2):=
        𝒰 rfl fun T _=>by ring
      rw [h1,𝔨,𝔧,←𝓩,𝒩,nsmul_eq_mul]
      have hv:∑T∈P,Z T=(P.card:ℝ)*EZ:=by
        dsimp only [EZ];rw [mul_div_cancel₀ _ aN.ne']
      rw [hv];ring
    rw [hC,sub_div,mul_div_cancel_left₀ _ aN.ne']
    linarith
  have ka: ((aW.card:ℝ)/ (P.card:ℝ))* (c_avoid*a3/4)^2≤
      (∑T∈P,(Z T-EZ)^2)/ (P.card:ℝ):=by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ aN.le
    calc (aW.card:ℝ)* (c_avoid*a3/4)^2
        =∑_T∈aW,(c_avoid*a3/4)^2:=by rw [𝒩,nsmul_eq_mul]
      _≤∑T∈aW,(Z T-EZ)^2:=𝒯 fun T hT=>by
          have lJ:Z T≤a6:=(𝒜.mp hT).2
          have lG:0≤c_avoid*a3/4:=by have :=ak;have :=aL;positivity
          have :c_avoid*a3/4≤EZ-Z T:=by linarith
          nlinarith
      _≤∑T∈P,(Z T-EZ)^2:=
          𝓣 (𝓁 _ _) fun _ _ _=>sq_nonneg _
  have hA:0< (c_avoid*a3)^2:=by have :=ak;have :=aL;positivity
  have h1:=ka.trans l9
  rw [div_le_div_iff₀ aN (mul_pos hA an)]
  have h2: (aW.card:ℝ)* (c_avoid*a3/4)^2* (n:ℝ)^ ((1:ℝ)/4)≤300* (P.card:ℝ):=by
    have :=(div_le_div_iff₀ aN an).mp (by rwa [div_mul_eq_mul_div] at h1)
    linarith
  nlinarith
end InsideEdges
private lemma e8 {n:ℕ} (U A T:Finset (Fin n)) (f:Fin n→Fin n)
    (aP:Disjoint U A) (hf:𝓙 f (U:Set (Fin n)))
    (ek:U.card+A.card+2≤n)
    (hT:T∈ (𝒞\U.image f).powersetCard A.card):
    2* (𝒞.filter fun σ:Alt n=> (∀u∈U,σ.1 u=f u)∧A.image σ.1=T).card=
      A.card.factorial* (n- (U.card+A.card)).factorial:=by
  classical
  have ba:T⊆𝒞\U.image f:=(𝓔.mp hT).1
  have aW:T.card=A.card:=(𝓔.mp hT).2
  let S:=𝒞.filter fun σ:Alt n=> (∀u∈U,σ.1 u=f u)∧A.image σ.1=T
  let an (e:A≃T):Finset (Alt n):=
    𝒞.filter fun σ:Alt n=>
      ∀u∈U∪A,σ.1 u=if hu:u∈U then f u else if ha:u∈A then (e ⟨u,ha⟩).1 else u
  have df:S=𝒞.biUnion an:=by
    ext σ
    simp only [S,an,𝒜,𝒥,true_and,𝒷]
    constructor
    · rintro ⟨dS,dP⟩
      have dN:∀a:A,σ.1 a.1∈T:=fun a=>dP▸𝓀 σ.1 a.2
      let φ:A→T:=fun a=> ⟨σ.1 a.1,dN a⟩
      have d6:𝔘 φ:=fun a₁ a₂ h=>Subtype.ext (σ.1.injective (congrArg Subtype.val h))
      have cf:𝒪 A=𝒪 T:=by simp [aW]
      have d1:𝕍 φ:=(𝕐 φ).mpr ⟨d6,cf⟩
      refine ⟨Equiv.ofBijective φ d1, ?_⟩
      intro u hu
      by_cases a0:u∈U
      · simp [a0,dS u a0]
      · have af:u∈A:=(𝓋.mp hu).resolve_left a0
        simp [a0,af,φ]
    · rintro ⟨e,he⟩
      refine ⟨fun u hu=> ?_, ?_⟩
      · have h1:=he u (𝒵 A hu)
        simpa [hu] using h1
      · ext y
        simp only [𝒳]
        constructor
        · rintro ⟨a,ha,rfl⟩
          have ar:a∉U:=𝔒.mp aP ha
          have h1:=he a (𝒬 U ha)
          simp only [ar,↓reduceDIte,ha] at h1
          rw [h1]
          exact (e ⟨a,ha⟩).2
        · intro hy
          refine ⟨(e.symm ⟨y,hy⟩).1,(e.symm ⟨y,hy⟩).2, ?_⟩
          have ar: (e.symm ⟨y,hy⟩).1∉U:=𝔒.mp aP (e.symm ⟨y,hy⟩).2
          have h1:=he (e.symm ⟨y,hy⟩).1 (𝒬 U (e.symm ⟨y,hy⟩).2)
          simp only [ar,↓reduceDIte,(e.symm ⟨y,hy⟩).2] at h1
          rw [h1]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  have ct:𝓊 (𝒞:Finset (A≃T)) an:=by
    intro ei _ ej _ ec
    dsimp only [𝓜]
    rw [𝒹]
    intro σ h1 h2
    have ea:=(𝒜.mp h1).2
    have eb:=(𝒜.mp h2).2
    apply ec
    ext ⟨a,ha⟩
    have ar:a∉U:=𝔒.mp aP ha
    have bP:=ea a (𝒬 U ha)
    have bS:=eb a (𝒬 U ha)
    simp only [ar,↓reduceDIte,ha] at bP bS
    exact congrArg Fin.val (bP.symm.trans bS)
  have bW:∀e:A≃T,2* (an e).card=(n- (U.card+A.card)).factorial:=by
    intro e
    let g:Fin n→Fin n:=fun u=>
      if hu:u∈U then f u else if ha:u∈A then (e ⟨u,ha⟩).1 else u
    have dc:𝓙 g ((U∪A:Finset (Fin n)):Set (Fin n)):=by
      intro u hu v hv aa
      simp only [𝕫,Set.mem_union,𝔡] at hu hv
      by_cases a0:u∈U<;>by_cases ab:v∈U
      · simp only [g,a0,ab,↓reduceDIte] at aa
        exact hf a0 ab aa
      · have aN:v∈A:=hv.resolve_left ab
        simp only [g,a0,ab,aN,↓reduceDIte] at aa
        have aS:f u∈T:=aa▸ (e ⟨v,aN⟩).2
        exact absurd (𝓀 f a0) (𝒦.mp (ba aS)).2
      · have af:u∈A:=hu.resolve_left a0
        simp only [g,a0,ab,af,↓reduceDIte] at aa
        have aS:f v∈T:=aa.symm▸ (e ⟨u,af⟩).2
        exact absurd (𝓀 f ab) (𝒦.mp (ba aS)).2
      · have af:u∈A:=hu.resolve_left a0
        have aN:v∈A:=hv.resolve_left ab
        simp only [g,a0,ab,af,aN,↓reduceDIte] at aa
        have heq: (⟨u,af⟩:A)=⟨v,aN⟩:=e.injective (Subtype.ext aa)
        exact congrArg Subtype.val heq
    have ca: (U∪A).card=U.card+A.card:=𝔂 aP
    have bc:=bI (U∪A) (by omega) g dc
    rw [ca] at bc
    exact bc
  have hsum:2*S.card=∑e:A≃T,2* (an e).card:=by
    rw [df,𝓥 ct,𝓩]
  rw [hsum]
  have da:∑e:A≃T,2* (an e).card=∑_e:A≃T,(n- (U.card+A.card)).factorial:=
    𝒰 rfl fun e _=>bW e
  rw [da,𝒩,𝓛,smul_eq_mul]
  congr 1
  have cr:𝒪 A=𝒪 T:=by simp [aW]
  have dW:Nonempty (A≃T):=𝕏.mp cr
  obtain ⟨e0⟩:=dW
  have dL:𝒪 (A≃T)=𝒪 (Equiv.Perm A):=
    𝔇 (Equiv.equivCongr (Equiv.refl A) e0.symm)
  rw [dL,𝔙,𝔍]
private lemma eE {n:ℕ} (U A:Finset (Fin n)) (f:Fin n→Fin n)
    (ab:Disjoint U A) (hf:𝓙 f (U:Set (Fin n)))
    (aN:U.card+A.card+2≤n) (aa:Finset (Fin n)→Prop) [DecidablePred aa]:
    let Ω:=𝒞.filter fun σ:Alt n=>∀u∈U,σ.1 u=f u
    let P:=(𝒞\U.image f).powersetCard A.card
    ((Ω.filter fun σ=>aa (A.image σ.1)).card:ℝ)/ (Ω.card:ℝ)=
      ((P.filter aa).card:ℝ)/ (P.card:ℝ):=by
  classical
  intro Ω P
  have an:∀σ∈Ω,A.image σ.1∈P:=by
    intro σ hσ
    have a0:=(𝒜.mp hσ).2
    rw [𝓔]
    refine ⟨?_,𝒴 A σ.1.injective⟩
    intro y hy
    obtain ⟨a,ha,rfl⟩:=𝒳.mp hy
    rw [𝒦]
    refine ⟨𝒥 _, ?_⟩
    intro bW
    obtain ⟨u,hu,cr⟩:=𝒳.mp bW
    have :σ.1 u=σ.1 a:=(a0 u hu).trans cr
    exact 𝒹.mp ab hu (σ.1.injective this▸ha)
  have ba:Ω.filter (fun σ=>aa (A.image σ.1))=
      (P.filter aa).biUnion fun T=>𝒞.filter fun σ:Alt n=> (∀u∈U,σ.1 u=f u)∧A.image σ.1=T:=by
    ext σ
    simp only [Ω,𝒜,𝒥,true_and,𝒷]
    constructor
    · rintro ⟨a0,hB⟩
      exact ⟨A.image σ.1,⟨an σ (𝒜.mpr ⟨𝒥 _,a0⟩),hB⟩,a0,rfl⟩
    · rintro ⟨T,⟨_,ca⟩,a0,cf⟩
      exact ⟨a0,cf▸ca⟩
  have aW:Ω=
      P.biUnion fun T=>𝒞.filter fun σ:Alt n=> (∀u∈U,σ.1 u=f u)∧A.image σ.1=T:=by
    ext σ
    simp only [Ω,𝒜,𝒥,true_and,𝒷]
    constructor
    · intro a0
      exact ⟨A.image σ.1,an σ (𝒜.mpr ⟨𝒥 _,a0⟩),a0,rfl⟩
    · rintro ⟨T,_,a0,_⟩
      exact a0
  have ar:∀S':Finset (Finset (Fin n)),
      𝓊 (S':Set (Finset (Fin n)))
        (fun T=>𝒞.filter fun σ:Alt n=> (∀u∈U,σ.1 u=f u)∧A.image σ.1=T):=by
    intro S' d6 _ da _ ct
    dsimp only [𝓜]
    rw [𝒹]
    intro σ h1 h2
    exact ct ((𝒜.mp h1).2.2.symm.trans (𝒜.mp h2).2.2)
  have aS:2* (Ω.filter fun σ=>aa (A.image σ.1)).card=
      (P.filter aa).card* (A.card.factorial* (n- (U.card+A.card)).factorial):=by
    rw [ba,𝓥 (ar _),𝓩]
    rw [𝒰 rfl fun T hT=>
      e8 U A T f ab hf aN (𝒜.mp hT).1]
    rw [𝒩,smul_eq_mul]
  have af:2*Ω.card=
      P.card* (A.card.factorial* (n- (U.card+A.card)).factorial):=by
    rw [aW,𝓥 (ar _),𝓩]
    rw [𝒰 rfl fun T hT=>e8 U A T f ab hf aN hT]
    rw [𝒩,smul_eq_mul]
  have d1: (0:ℝ)< (A.card.factorial* (n- (U.card+A.card)).factorial:ℕ):=by
    exact_mod_cast Nat.mul_pos (𝓇 _) (𝓇 _)
  have bP: (0:ℝ)< (P.card:ℝ):=by
    have aP: (𝒞\U.image f).card=n-U.card:=by
      rw [𝓍,𝓖,𝓛,𝓚,
        𝔢 hf]
    have bS:P.card=(n-U.card).choose A.card:=by rw [𝓠,aP]
    rw [bS]
    exact_mod_cast 𝔥 (by omega)
  have bc: (0:ℝ)< (Ω.card:ℝ):=by
    have h2: (2:ℝ)* (Ω.card:ℝ)=(P.card:ℝ)* ((A.card.factorial* (n- (U.card+A.card)).factorial:ℕ):ℝ):=by
      exact_mod_cast af
    nlinarith
  rw [div_eq_div_iff bc.ne' bP.ne']
  have df: (2:ℝ)* ((Ω.filter fun σ=>aa (A.image σ.1)).card:ℝ)=
      ((P.filter aa).card:ℝ)* ((A.card.factorial* (n- (U.card+A.card)).factorial:ℕ):ℝ):=by
    exact_mod_cast aS
  have dc: (2:ℝ)* (Ω.card:ℝ)=
      (P.card:ℝ)* ((A.card.factorial* (n- (U.card+A.card)).factorial:ℕ):ℝ):=by
    exact_mod_cast af
  nlinarith
section MainProof
private lemma bT {n:ℕ} {ι:Type*} [DecidableEq ι]
    {s:Finset ι} {f:ι→Finset (Alt n)}
    (h:𝓊 (s:Set ι) f):
    μ (s.biUnion f)=∑i∈s,μ (f i):=by
  unfold μ
  rw [𝓥 h,𝓭,𝓢]
private lemma kr {n:ℕ} (hn:100000≤n) (S:Finset (Alt n))
    (dN:ProdFree (S:Set (Alt n))) (x:Fin n) (I:Finset (Fin n))
    (aN:x∉I) (cf:2*a2*𝒢 (n:ℝ)≤ (I.card:ℝ))
    (an: (I.card:ℝ)≤ (a4/2)*𝒢 (n:ℝ))
    (hD:μ ((𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I)\S)<
      c_avoid*a2/𝒢 (n:ℝ)):
    ∀σ∈S,σ.1 x≠x:=by
  classical
  let a0:=𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I
  intro σ hσ ar
  let A:=I∪I.image σ.1
  let G:=𝒞.filter fun α:Alt n=>α.1 x∈I∧∀a∈A,α.1 a∉I
  have dP:x∉A:=by
    intro hx
    rcases 𝓋.mp hx with h1 | h2
    · exact aN h1
    · obtain ⟨a,ha,da⟩:=𝒳.mp h2
      exact aN (σ.1.injective (da.trans ar.symm)▸ha)
  have aW: (A.card:ℝ)≤16*𝒢 (n:ℝ):=by
    have h1:A.card≤I.card+ (I.image σ.1).card:=𝓓 _ _
    have h2: (I.image σ.1).card=I.card:=𝒴 _ σ.1.injective
    have h3: (A.card:ℝ)≤2* (I.card:ℝ):=by exact_mod_cast (by omega :A.card≤2*I.card)
    unfold a4 at an
    linarith
  have bP: (I.card:ℝ)≤16*𝒢 (n:ℝ):=by
    unfold a4 at an;linarith
  have dW:2*c_avoid*a2/𝒢 (n:ℝ)≤μ G:=by
    have ct:G=I.biUnion fun y=>
        𝒞.filter fun α:Alt n=> (∀u∈ ({x}:Finset (Fin n)),α.1 u=y)∧∀a∈A,α.1 a∉I:=by
      ext α
      simp only [G,𝒜,𝒥,true_and,𝒷,𝒿]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨α.1 x,h1,fun u hu=>by rw [hu],h2⟩
      · rintro ⟨y,hy,h1,h2⟩
        exact ⟨(h1 x rfl).symm▸hy,h2⟩
    have bS:𝓊 (I:Set (Fin n))
        (fun y=>𝒞.filter fun α:Alt n=> (∀u∈ ({x}:Finset (Fin n)),α.1 u=y)∧∀a∈A,α.1 a∉I):=by
      intro ei _ ej _ dL
      dsimp only [𝓜]
      rw [𝒹]
      intro α h1 h2
      exact dL (((𝒜.mp h1).2.1 x (𝓷 x)).symm.trans
        ((𝒜.mp h2).2.1 x (𝓷 x)))
    have hsum:μ G=∑y∈I,μ (𝒞.filter fun α:Alt n=>
        (∀u∈ ({x}:Finset (Fin n)),α.1 u=y)∧∀a∈A,α.1 a∉I):=by
      rw [ct,bT bS]
    have d6:∀y∈I,c_avoid/ (n:ℝ)≤μ (𝒞.filter fun α:Alt n=>
        (∀u∈ ({x}:Finset (Fin n)),α.1 u=y)∧∀a∈A,α.1 a∉I):=by
      intro y _
      have aS:Disjoint ({x}:Finset (Fin n)) A:=𝓱.mpr dP
      have cr:𝓙 (fun _:Fin n=>y) (({x}:Finset (Fin n)):Set (Fin n)):=by
        intro u hu v hv _;simp only [𝓒,𝓑] at hu hv;exact hu.trans hv.symm
      have h1:=cP hn {x} A I aS (by simp) aW bP (fun _=>y) cr
      have df:μ (𝒞.filter fun α:Alt n=>∀u∈ ({x}:Finset (Fin n)),α.1 u=y)=1/ (n:ℝ):=by
        convert bk (by omega) x y using 2
        ext α;simp
      rw [df,mul_one_div] at h1
      exact h1
    have bW: (I.card:ℝ)* (c_avoid/ (n:ℝ))≤μ G:=by
      rw [hsum]
      calc (I.card:ℝ)* (c_avoid/ (n:ℝ))
          =∑_y∈I,c_avoid/ (n:ℝ):=by rw [𝒩,nsmul_eq_mul]
        _≤_:=𝒯 d6
    have ab: (0:ℝ)< (n:ℝ):=by positivity
    have af:0<𝒢 (n:ℝ):=𝓗.mpr ab
    have ca:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 ab.le
    have d1:2*c_avoid*a2/𝒢 (n:ℝ)≤ (I.card:ℝ)* (c_avoid/ (n:ℝ)):=by
      rw [mul_div_assoc',div_le_div_iff₀ af ab]
      have h1:=mul_le_mul_of_nonneg_right cf ak.le
      have h2:=mul_le_mul_of_nonneg_right h1 af.le
      have h3:2*c_avoid*a2* (n:ℝ)=2*a2*𝒢 (n:ℝ)*c_avoid*𝒢 (n:ℝ):=by
        calc 2*c_avoid*a2* (n:ℝ)
            =2*c_avoid*a2* (𝒢 (n:ℝ)*𝒢 (n:ℝ)):=by rw [ca]
          _=2*a2*𝒢 (n:ℝ)*c_avoid*𝒢 (n:ℝ):=by ring
      linarith
    exact d1.trans bW
  have ea:μ G≤2*μ (a0\S):=by
    let G1:=G.filter fun α=>α∉S
    let G2:=G.filter fun α=>α*σ∉S
    have dc:G⊆G1∪G2:=by
      intro α aa
      by_cases h1:α∈S
      · by_cases h2:α*σ∈S
        · exact absurd h2 (dN α h1 σ hσ)
        · exact 𝒬 _ (𝒜.mpr ⟨aa,h2⟩)
      · exact 𝒵 _ (𝒜.mpr ⟨aa,h1⟩)
    have ba:G1⊆a0\S:=by
      intro α aa
      have ⟨hαG,hαnS⟩:=𝒜.mp aa
      have ⟨hxα,hAα⟩:=(𝒜.mp hαG).2
      exact 𝒦.mpr ⟨𝒜.mpr ⟨𝒥 _,hxα,
        fun a ha=>hAα a (𝒵 _ ha)⟩,hαnS⟩
    have bc:G2.image (fun α=>α*σ)⊆a0\S:=by
      intro β dS
      obtain ⟨α,aa,rfl⟩:=𝒳.mp dS
      have ⟨hαG,hαnS⟩:=𝒜.mp aa
      have ⟨hxα,hAα⟩:=(𝒜.mp hαG).2
      refine 𝒦.mpr ⟨𝒜.mpr ⟨𝒥 _, ?_, ?_⟩,hαnS⟩
      · show α.1 (σ.1 x)∈I;rw [ar];exact hxα
      · intro a ha
        show α.1 (σ.1 a)∉I
        exact hAα (σ.1 a) (𝒬 _ (𝓀 σ.1 ha))
    have aP:G2.card≤ (a0\S).card:=by
      have hinj:𝔘 (fun α:Alt n=>α*σ):=mul_left_injective σ
      rw [←𝒴 G2 hinj]
      exact 𝒲 bc
    have eb:μ G1≤μ (a0\S):=aG ba
    have ec:μ G2≤μ (a0\S):=by
      unfold μ
      exact div_le_div_of_nonneg_right (by exact_mod_cast aP) (by positivity)
    calc μ G≤μ (G1∪G2):=aG dc
      _≤μ G1+μ G2:=b6 G1 G2
      _≤2*μ (a0\S):=by linarith
  change μ (a0\S)<c_avoid*a2/𝒢 (n:ℝ) at hD
  have ek:2*μ (a0\S)<2*c_avoid*a2/𝒢 (n:ℝ):=by
    have :2* (c_avoid*a2/𝒢 (n:ℝ))=2*c_avoid*a2/𝒢 (n:ℝ):=by ring
    linarith
  linarith
set_option maxHeartbeats 800000 in
private lemma j2 {n:ℕ} (hn:100000≤n)
    (l0: (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50)≤ (1/200:ℝ)/𝒢 (n:ℝ))
    (ho: (2/a3)* (n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50)≤a2*𝒢 (n:ℝ))
    (hr: (n:ℝ)^ (-(33:ℝ)/50)<c_avoid*a2/𝒢 (n:ℝ))
    (S:Finset (Alt n)) (hT:ProdFree (S:Set (Alt n)))
    (bW:∀ (z:Fin n) (K:Finset (Fin n)),
      (𝒞.filter fun π:Alt n=>π.1 z∈K∧∀a∈K,π.1 a∉K).card≤S.card)
    (x:Fin n) (I:Finset (Fin n))
    (ek:μ (S\𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I)<
      (n:ℝ)^ (-(33:ℝ)/50)):
    let p (j:Fin n):ℝ:=
      ((S.filter fun π=>π.1 x=j).card:ℝ)/ ((𝒞.filter fun π:Alt n=>π.1 x=j).card:ℝ)
    let J:Finset (Fin n):=𝒞.filter fun j=>a3≤p j
    let F:Finset (Alt n):=𝒞.filter fun π:Alt n=>π.1 x∈J∧∀a∈J,π.1 a∉J
    x∉J∧a2*𝒢 (n:ℝ)≤ (J.card:ℝ)∧ (J.card:ℝ)≤a4*𝒢 (n:ℝ)∧
      μ (F\S)≤μ (S\F)∧μ (F\S)≤ (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50):=by
  classical
  intro p J F
  let a0:=𝒞.filter fun π:Alt n=>π.1 x∈I∧∀a∈I,π.1 a∉I
  have aa: (0:ℝ)< (n:ℝ):=by positivity
  have eA:0<𝒢 (n:ℝ):=𝓗.mpr aa
  have ar: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb (by omega)
  have eB:μ (a0\S)≤μ (S\a0):=by
    unfold μ
    apply div_le_div_of_nonneg_right _ ar.le
    have h1:a0.card≤S.card:=bW x I
    have h2: (a0\S).card+ (a0∩S).card=a0.card:=𝒻 a0 S
    have h3: (S\a0).card+ (S∩a0).card=S.card:=𝒻 S a0
    rw [𝓽] at h3
    exact_mod_cast (by omega : (a0\S).card≤ (S\a0).card)
  have eC:μ (a0\S)< (n:ℝ)^ (-(33:ℝ)/50):=eB.trans_lt ek
  have hZ: (1/32:ℝ)/𝒢 (n:ℝ)≤μ S:=by
    obtain ⟨z,K,_,hK⟩:=i2 (n:=n) (by omega)
    refine hK.trans ?_
    unfold μ
    exact div_le_div_of_nonneg_right (by exact_mod_cast bW z K) ar.le
  have ea: (1/40:ℝ)/𝒢 (n:ℝ)≤μ a0:=by
    have an:S⊆a0∪ (S\a0):=fun π hπ=>by
      by_cases h:π∈a0
      · exact 𝒵 _ h
      · exact 𝒬 _ (𝒦.mpr ⟨hπ,h⟩)
    have h1:μ S≤μ a0+μ (S\a0):=(aG an).trans (b6 _ _)
    have h2: (n:ℝ)^ (-(33:ℝ)/50)≤ (1/200:ℝ)/𝒢 (n:ℝ):=by
      have hE: (0:ℝ)< (n:ℝ)^ (-(33:ℝ)/50):=𝔗 aa _
      have kY: (1:ℝ)≤1+200/a3:=by have :=aL;linarith [div_pos (show (0:ℝ)<200 by norm_num) this]
      nlinarith
    have h3: (1/40:ℝ)/𝒢 (n:ℝ)=(1/32:ℝ)/𝒢 (n:ℝ)- (1/160:ℝ)/𝒢 (n:ℝ):=by ring
    have h4: (1/200:ℝ)/𝒢 (n:ℝ)≤ (1/160:ℝ)/𝒢 (n:ℝ):=
      div_le_div_of_nonneg_right (by norm_num) eA.le
    linarith
  obtain ⟨cr,h9,bc⟩:=ig (by omega) x I ea
  have fw:∀σ∈S,σ.1 x≠x:=kr hn S hT x I cr h9 bc (eC.trans hr)
  have hV:x∉J:=by
    intro hx
    have hp:a3≤p x:=(𝒜.mp hx).2
    have ba:S.filter (fun π=>π.1 x=x)= ∅ :=by
      ext π;simp only [𝒜,𝒽,iff_false]
      rintro ⟨h1,h2⟩;exact fw π h1 h2
    have l8:p x=0:=by dsimp only [p];rw [ba];simp
    linarith [aL]
  have dc:∀j:Fin n,p j=(n:ℝ)*μ (S.filter fun π=>π.1 x=j):=by
    intro j
    have aN:=bk (by omega) x j
    unfold μ at aN⊢
    dsimp only [p]
    have kW: ((𝒞.filter fun π:Alt n=>π.1 x=j).card:ℝ)≠0:=by
      intro h0;rw [h0,zero_div] at aN;exact (one_div_pos.mpr aa).ne' aN.symm
    have h7: ((𝒞.filter fun π:Alt n=>π.1 x=j).card:ℝ)=
        (𝒪 (Alt n):ℝ)/ (n:ℝ):=by
      have :=(div_eq_iff ar.ne').mp aN
      linarith [show (1/ (n:ℝ))* (𝒪 (Alt n):ℝ)=(𝒪 (Alt n):ℝ)/ (n:ℝ) by ring]
    rw [h7]
    field_simp
  have hX: ((I\J).card:ℝ)* (a3/ (n:ℝ))≤μ (a0\S):=by
    have an: (I\J).biUnion (fun i=> (a0\S).filter fun π=>π.1 x=i)⊆a0\S:=by
      intro π hπ;obtain ⟨_,_,h2⟩:=𝒷.mp hπ;exact (𝒜.mp h2).1
    have bS:𝓊 ((I\J:Finset (Fin n)):Set (Fin n))
        (fun i=> (a0\S).filter fun π=>π.1 x=i):=by
      intro i₁ _ i₂ _ cf;dsimp only [𝓜];rw [𝒹]
      intro π h1 h2;exact cf ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    have h1:∑i∈I\J,μ ((a0\S).filter fun π=>π.1 x=i)≤μ (a0\S):=by
      rw [←bT bS];exact aG an
    refine le_trans ?_ h1
    rw [←nsmul_eq_mul,←𝒩]
    refine 𝒯 fun i hi=> ?_
    have hR:i∈I:=(𝒦.mp hi).1
    have hC:i∉J:=(𝒦.mp hi).2
    have l7:p i<a3:=by
      by_contra dP;push Not at dP
      exact hC (𝒜.mpr ⟨𝒥 _,dP⟩)
    have ka:c_avoid/ (n:ℝ)≤μ (a0.filter fun π=>π.1 x=i):=by
      have ec:Disjoint ({x}:Finset (Fin n)) I:=𝓱.mpr cr
      have d6: (I.card:ℝ)≤16*𝒢 (n:ℝ):=by unfold a4 at bc;linarith
      have hz:𝓙 (fun _:Fin n=>i) (({x}:Finset (Fin n)):Set (Fin n)):=by
        intro u hu v hv _;simp only [𝓒,𝓑] at hu hv;exact hu.trans hv.symm
      have ca:=cP hn {x} I I ec (by simp) d6 d6 (fun _=>i) hz
      have ht:μ (𝒞.filter fun π:Alt n=>∀u∈ ({x}:Finset (Fin n)),π.1 u=i)=1/ (n:ℝ):=by
        convert bk (by omega) x i using 2;ext π;simp
      rw [ht] at ca
      have es: (𝒞.filter fun π:Alt n=> (∀u∈ ({x}:Finset (Fin n)),π.1 u=i)∧∀a∈I,π.1 a∉I)=
          a0.filter fun π=>π.1 x=i:=by
        ext π;simp only [a0,𝒜,𝒥,true_and,𝒿]
        constructor
        · rintro ⟨h1,h2⟩;exact ⟨⟨(h1 x rfl).symm▸hR,h2⟩,h1 x rfl⟩
        · rintro ⟨⟨_,h2⟩,h3⟩;exact ⟨fun u hu=>hu▸h3,h2⟩
      rw [es,mul_one_div] at ca;exact ca
    have af:a0.filter (fun π=>π.1 x=i)⊆
        ((a0\S).filter fun π=>π.1 x=i)∪ (S.filter fun π=>π.1 x=i):=by
      intro π hπ
      have ⟨ab,hπx⟩:=𝒜.mp hπ
      by_cases aS:π∈S
      · exact 𝒬 _ (𝒜.mpr ⟨aS,hπx⟩)
      · exact 𝒵 _ (𝒜.mpr ⟨𝒦.mpr ⟨ab,aS⟩,hπx⟩)
    have hle:μ (a0.filter fun π=>π.1 x=i)≤
        μ ((a0\S).filter fun π=>π.1 x=i)+μ (S.filter fun π=>π.1 x=i):=
      (aG af).trans (b6 _ _)
    have kc:μ (S.filter fun π=>π.1 x=i)<a3/ (n:ℝ):=by
      have :=dc i
      rw [lt_div_iff₀ aa];linarith
    have ih:2*a3≤c_avoid:=by unfold a3;linarith [ak]
    have l6:a3/ (n:ℝ)≤c_avoid/ (n:ℝ)-a3/ (n:ℝ):=by
      rw [←sub_div];exact div_le_div_of_nonneg_right (by linarith) aa.le
    linarith
  have hY: ((J\I).card:ℝ)* (a3/ (n:ℝ))≤μ (S\a0):=by
    have an: (J\I).biUnion (fun j=>S.filter fun π=>π.1 x=j)⊆S\a0:=by
      intro π hπ
      obtain ⟨j,hj,hN⟩:=𝒷.mp hπ
      have ⟨aS,hπx⟩:=𝒜.mp hN
      refine 𝒦.mpr ⟨aS, ?_⟩
      intro ab
      exact (𝒦.mp hj).2 (hπx▸ (𝒜.mp ab).2.1)
    have bS:𝓊 ((J\I:Finset (Fin n)):Set (Fin n))
        (fun j=>S.filter fun π=>π.1 x=j):=by
      intro l4 _ l5 _ cf;dsimp only [𝓜];rw [𝒹]
      intro π h1 h2;exact cf ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    have h1:∑j∈J\I,μ (S.filter fun π=>π.1 x=j)≤μ (S\a0):=by
      rw [←bT bS];exact aG an
    refine le_trans ?_ h1
    rw [←nsmul_eq_mul,←𝒩]
    refine 𝒯 fun j hj=> ?_
    have hU:a3≤p j:=(𝒜.mp (𝒦.mp hj).1).2
    rw [dc j] at hU
    rw [div_le_iff₀ aa];linarith
  have ct: ((I\J).card:ℝ)+ ((J\I).card:ℝ)≤
      (2/a3)* (n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50):=by
    have hsum: (((I\J).card:ℝ)+ ((J\I).card:ℝ))* (a3/ (n:ℝ))≤
        2* (n:ℝ)^ (-(33:ℝ)/50):=by linarith
    have ey:0<a3/ (n:ℝ):=div_pos aL aa
    have h1:=(le_div_iff₀ ey).mpr hsum
    have h2:2* (n:ℝ)^ (-(33:ℝ)/50)/ (a3/ (n:ℝ))=
        (2/a3)* (n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50):=by
      have :=aL.ne';field_simp
    linarith
  have iv: ((I\J).card:ℝ)+ ((J\I).card:ℝ)≤a2*𝒢 (n:ℝ):=
    ct.trans ho
  have hl:a2*𝒢 (n:ℝ)≤ (J.card:ℝ):=by
    have bP:I.card≤J.card+ (I\J).card:=by
      have h1:I⊆J∪ (I\J):=fun a ha=>by
        by_cases h:a∈J;exact 𝒵 _ h;exact 𝒬 _ (𝒦.mpr ⟨ha,h⟩)
      exact (𝒲 h1).trans (𝓓 _ _)
    have eD: (I.card:ℝ)≤ (J.card:ℝ)+ ((I\J).card:ℝ):=by exact_mod_cast bP
    have hS: (0:ℝ)≤ ((J\I).card:ℝ):=𝒸 _
    linarith
  have hh: (J.card:ℝ)≤a4*𝒢 (n:ℝ):=by
    have bP:J.card≤I.card+ (J\I).card:=by
      have h1:J⊆I∪ (J\I):=fun a ha=>by
        by_cases h:a∈I;exact 𝒵 _ h;exact 𝒬 _ (𝒦.mpr ⟨ha,h⟩)
      exact (𝒲 h1).trans (𝓓 _ _)
    have eD: (J.card:ℝ)≤ (I.card:ℝ)+ ((J\I).card:ℝ):=by exact_mod_cast bP
    have hS: (0:ℝ)≤ ((I\J).card:ℝ):=𝒸 _
    have hab:a2≤a4/2:=by unfold a2 a4;norm_num
    nlinarith
  have ej:μ (F\S)≤μ (S\F):=by
    unfold μ
    apply div_le_div_of_nonneg_right _ ar.le
    have h1:F.card≤S.card:=bW x J
    have h2: (F\S).card+ (F∩S).card=F.card:=𝒻 F S
    have h3: (S\F).card+ (S∩F).card=S.card:=𝒻 S F
    rw [𝓽] at h3
    exact_mod_cast (by omega : (F\S).card≤ (S\F).card)
  have kZ:μ (F\a0)≤ (200/a3)* (n:ℝ)^ (-(33:ℝ)/50):=by
    let E1:=(J\I).biUnion fun y=>𝒞.filter fun π:Alt n=>π.1 x=y
    let E2:=((I\J)×ˢ I).biUnion fun p=>
      I.biUnion fun y=>𝒞.filter fun π:Alt n=>π.1 x=y∧π.1 p.1=p.2
    let E3:=(I×ˢ (I\J)).biUnion fun p=>
      I.biUnion fun y=>𝒞.filter fun π:Alt n=>π.1 x=y∧π.1 p.1=p.2
    have af:F\a0⊆E1∪ (E2∪E3):=by
      intro π hπ
      have ⟨ab,hπnFI⟩:=𝒦.mp hπ
      have ⟨hxJ',hJavoid⟩:=(𝒜.mp ab).2
      by_cases aP:π.1 x∈I
      · have hex:∃a∈I,π.1 a∈I:=by
          by_contra dL;push Not at dL
          exact hπnFI (𝒜.mpr ⟨𝒥 _,aP,dL⟩)
        obtain ⟨a,aW,df⟩:=hex
        by_cases dN:a∈J
        · have h8:π.1 a∉J:=hJavoid a dN
          refine 𝒬 _ (𝒬 _ ?_)
          exact 𝒷.mpr ⟨(a,π.1 a),𝒱.mpr ⟨aW,𝒦.mpr ⟨df,h8⟩⟩,
            𝒷.mpr ⟨π.1 x,aP,𝒜.mpr ⟨𝒥 _,rfl,rfl⟩⟩⟩
        · refine 𝒬 _ (𝒵 _ ?_)
          exact 𝒷.mpr ⟨(a,π.1 a),𝒱.mpr ⟨𝒦.mpr ⟨aW,dN⟩,df⟩,
            𝒷.mpr ⟨π.1 x,aP,𝒜.mpr ⟨𝒥 _,rfl,rfl⟩⟩⟩
      · exact 𝒵 _ (𝒷.mpr ⟨π.1 x,𝒦.mpr ⟨hxJ',aP⟩,
          𝒜.mpr ⟨𝒥 _,rfl⟩⟩)
    have hH:μ E1≤ ((J\I).card:ℝ)/ (n:ℝ):=by
      calc μ E1≤∑y∈J\I,μ (𝒞.filter fun π:Alt n=>π.1 x=y):=b5 _ _
        _=∑_y∈J\I,(1/ (n:ℝ)):=𝒰 rfl fun y _=>bk (by omega) x y
        _=((J\I).card:ℝ)/ (n:ℝ):=by rw [𝒩,nsmul_eq_mul];ring
    have ei: (0:ℝ)< (n:ℝ)-1:=by
      have : (100000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
      linarith
    have d1:∀ (a b y:Fin n),a∈I→
        μ (𝒞.filter fun π:Alt n=>π.1 x=y∧π.1 a=b)≤1/ ((n:ℝ)* ((n:ℝ)-1)):=by
      intro a b y aW
      have dS:x≠a:=fun h=>cr (h▸aW)
      by_cases dW:y=b
      · have ba: (𝒞.filter fun π:Alt n=>π.1 x=y∧π.1 a=b)= ∅ :=by
          ext π;simp only [𝒜,𝒥,true_and,𝒽,iff_false]
          rintro ⟨h1,h2⟩;exact dS (π.1.injective (h1.trans (dW.trans h2.symm)))
        rw [ba];simp only [μ,𝓫,𝔏,zero_div]
        exact div_nonneg zero_le_one (mul_pos aa ei).le
      · rw [bQ (by omega) dS dW]
    have hJ:μ E2≤ ((I\J).card:ℝ)* (I.card:ℝ)^2/ ((n:ℝ)* ((n:ℝ)-1)):=by
      calc μ E2≤∑p∈ (I\J)×ˢ I,∑y∈I,μ (𝒞.filter fun π:Alt n=>π.1 x=y∧π.1 p.1=p.2):=
              (b5 _ _).trans (𝒯 fun p _=>b5 _ _)
        _≤∑_p∈ (I\J)×ˢ I,∑_y∈I,(1/ ((n:ℝ)* ((n:ℝ)-1))):=
              𝒯 fun p hp=>𝒯 fun y _=>
                d1 p.1 p.2 y (𝒦.mp (𝒱.mp hp).1).1
        _=((I\J).card:ℝ)* (I.card:ℝ)^2/ ((n:ℝ)* ((n:ℝ)-1)):=by
              rw [𝒩,𝒩,𝓘,nsmul_eq_mul,nsmul_eq_mul]
              push_cast;ring
    have hM:μ E3≤ ((I\J).card:ℝ)* (I.card:ℝ)^2/ ((n:ℝ)* ((n:ℝ)-1)):=by
      calc μ E3≤∑p∈I×ˢ (I\J),∑y∈I,μ (𝒞.filter fun π:Alt n=>π.1 x=y∧π.1 p.1=p.2):=
              (b5 _ _).trans (𝒯 fun p _=>b5 _ _)
        _≤∑_p∈I×ˢ (I\J),∑_y∈I,(1/ ((n:ℝ)* ((n:ℝ)-1))):=
              𝒯 fun p hp=>𝒯 fun y _=>
                d1 p.1 p.2 y (𝒱.mp hp).1
        _=((I\J).card:ℝ)* (I.card:ℝ)^2/ ((n:ℝ)* ((n:ℝ)-1)):=by
              rw [𝒩,𝒩,𝓘,nsmul_eq_mul,nsmul_eq_mul]
              push_cast;ring
    have kX: (I.card:ℝ)^2≤16* (n:ℝ):=by
      unfold a4 at bc
      have l9:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 aa.le
      nlinarith
    have l1: (n:ℝ)/2≤ (n:ℝ)-1:=by
      have : (100000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
      linarith
    have da: (I.card:ℝ)^2/ ((n:ℝ)* ((n:ℝ)-1))≤32/ (n:ℝ):=by
      rw [div_le_div_iff₀ (by nlinarith) aa]
      nlinarith
    have hA:μ E2≤32* ((I\J).card:ℝ)/ (n:ℝ):=by
      refine hJ.trans ?_
      have h1:=mul_le_mul_of_nonneg_left da (𝒸 (I\J).card)
      have h2: ((I\J).card:ℝ)* (I.card:ℝ)^2/ ((n:ℝ)* ((n:ℝ)-1))=
          ((I\J).card:ℝ)* ((I.card:ℝ)^2/ ((n:ℝ)* ((n:ℝ)-1))):=by ring
      have h3: ((I\J).card:ℝ)* (32/ (n:ℝ))=32* ((I\J).card:ℝ)/ (n:ℝ):=by ring
      linarith
    have hB:μ E3≤32* ((I\J).card:ℝ)/ (n:ℝ):=by
      refine hM.trans ?_
      have h1:=mul_le_mul_of_nonneg_left da (𝒸 (I\J).card)
      have h2: ((I\J).card:ℝ)* (I.card:ℝ)^2/ ((n:ℝ)* ((n:ℝ)-1))=
          ((I\J).card:ℝ)* ((I.card:ℝ)^2/ ((n:ℝ)* ((n:ℝ)-1))):=by ring
      have h3: ((I\J).card:ℝ)* (32/ (n:ℝ))=32* ((I\J).card:ℝ)/ (n:ℝ):=by ring
      linarith
    have hF:μ (F\a0)≤65* (((I\J).card:ℝ)+ ((J\I).card:ℝ))/ (n:ℝ):=by
      have h1:μ (F\a0)≤μ E1+ (μ E2+μ E3):=
        (aG af).trans ((b6 _ _).trans (add_le_add le_rfl (b6 _ _)))
      have h2:μ E1+ (μ E2+μ E3)≤
          ((J\I).card:ℝ)/ (n:ℝ)+ (32* ((I\J).card:ℝ)/ (n:ℝ)+32* ((I\J).card:ℝ)/ (n:ℝ)):=
        add_le_add hH (add_le_add hA hB)
      have h3: ((J\I).card:ℝ)/ (n:ℝ)+ (32* ((I\J).card:ℝ)/ (n:ℝ)+32* ((I\J).card:ℝ)/ (n:ℝ))≤
          65* (((I\J).card:ℝ)+ ((J\I).card:ℝ))/ (n:ℝ):=by
        have l2: (0:ℝ)≤ ((I\J).card:ℝ)/ (n:ℝ):=div_nonneg (𝒸 _) aa.le
        have l3: (0:ℝ)≤ ((J\I).card:ℝ)/ (n:ℝ):=div_nonneg (𝒸 _) aa.le
        have ha:65* (((I\J).card:ℝ)+ ((J\I).card:ℝ))/ (n:ℝ)=
            65* (((I\J).card:ℝ)/ (n:ℝ))+65* (((J\I).card:ℝ)/ (n:ℝ)):=by ring
        have hb:32* ((I\J).card:ℝ)/ (n:ℝ)=32* (((I\J).card:ℝ)/ (n:ℝ)):=by ring
        linarith
      exact h1.trans (h2.trans h3)
    refine hF.trans ?_
    rw [div_le_iff₀ aa]
    have h4:65* ((2/a3)* (n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50))≤
        (200/a3)* (n:ℝ)^ (-(33:ℝ)/50)* (n:ℝ):=by
      have hE:0< (n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50)/a3:=
        div_pos (mul_pos aa (𝔗 aa _)) aL
      have h5:65* ((2/a3)* (n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50))=
          130* ((n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50)/a3):=by ring
      have h6: (200/a3)* (n:ℝ)^ (-(33:ℝ)/50)* (n:ℝ)=
          200* ((n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50)/a3):=by ring
      linarith
    linarith [mul_le_mul_of_nonneg_left ct (show (0:ℝ)≤65 by norm_num)]
  have eb:μ (F\S)≤ (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50):=by
    have af:F\S⊆ (a0\S)∪ (F\a0):=by
      intro π hπ
      have ⟨ab,hπnS⟩:=𝒦.mp hπ
      by_cases h:π∈a0
      · exact 𝒵 _ (𝒦.mpr ⟨h,hπnS⟩)
      · exact 𝒬 _ (𝒦.mpr ⟨ab,h⟩)
    have h1:=(aG af).trans (b6 _ _)
    linarith
  exact ⟨hV,hl,hh,ej,eb⟩
set_option maxHeartbeats 2000000 in
private lemma jq {n:ℕ} (hn:100000000≤n)
    (hF:100/a3≤𝒢 (n:ℝ))
    (lQ: (40000:ℝ)* (2*a4^2/a6)/ ((c_avoid*a3)^2* (n:ℝ)^ ((1:ℝ)/4))≤1/16)
    (S:Finset (Alt n)) (hz:ProdFree (S:Set (Alt n)))
    (x:Fin n) (J:Finset (Fin n)) (ct:x∉J)
    (lr:a2*𝒢 (n:ℝ)≤ (J.card:ℝ))
    (cf: (J.card:ℝ)≤a4*𝒢 (n:ℝ))
    (hB:∀j∈J,a3≤ ((S.filter fun π=>π.1 x=j).card:ℝ)/
      ((𝒞.filter fun π:Alt n=>π.1 x=j).card:ℝ))
    (kZ:μ ((𝒞.filter fun π:Alt n=>π.1 x∈J∧∀a∈J,π.1 a∉J)\S)≤
      (a6^2/ (16*a4))/𝒢 (n:ℝ)):
    let F:=𝒞.filter fun π:Alt n=>π.1 x∈J∧∀a∈J,π.1 a∉J
    μ ((S\F).filter fun σ=>σ.1 x∈J)≤μ (F\S)/4:=by
  classical
  intro F
  let H:=μ (F\S)
  let af (i:Fin n):ℝ:=
    (((F\S).filter fun π=>π.1 x=i).card:ℝ)/
    ((𝒞.filter fun π:Alt n=>π.1 x=i).card:ℝ)
  let a0:=J.filter fun i=>a6<af i
  have an: (0:ℝ)< (n:ℝ):=by positivity
  have l9:0<𝒢 (n:ℝ):=𝓗.mpr an
  have hC:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 an.le
  have ei: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb (by omega)
  have dP:∀v:Fin n,((𝒞.filter fun π:Alt n=>π.1 x=v).card:ℝ)=
      (𝒪 (Alt n):ℝ)/ (n:ℝ):=by
    intro v
    have hK:=bk (by omega) x v
    unfold μ at hK
    have :=(div_eq_iff ei.ne').mp hK
    linarith [show (1/ (n:ℝ))* (𝒪 (Alt n):ℝ)=(𝒪 (Alt n):ℝ)/ (n:ℝ) by ring]
  have hh:∀i:Fin n,af i=(n:ℝ)*μ ((F\S).filter fun π=>π.1 x=i):=by
    intro i;dsimp only [af];unfold μ;rw [dP i];field_simp
  have hA: (a0.card:ℝ)≤ (n:ℝ)*H/a6:=by
    have lE:a0.biUnion (fun i=> (F\S).filter fun π=>π.1 x=i)⊆F\S:=by
      intro π hπ;obtain ⟨_,_,h2⟩:=𝒷.mp hπ;exact (𝒜.mp h2).1
    have lu:𝓊 (a0:Set (Fin n)) (fun i=> (F\S).filter fun π=>π.1 x=i):=by
      intro i₁ _ i₂ _ lH;dsimp only [𝓜];rw [𝒹]
      intro π h1 h2;exact lH ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    have hsum:∑i∈a0,μ ((F\S).filter fun π=>π.1 x=i)≤H:=by
      rw [←bT lu];exact aG lE
    have lD: (a0.card:ℝ)* (a6/ (n:ℝ))≤∑i∈a0,μ ((F\S).filter fun π=>π.1 x=i):=by
      rw [←nsmul_eq_mul,←𝒩]
      refine 𝒯 fun i hi=> ?_
      have aP:a6<af i:=(𝒜.mp hi).2
      rw [hh i] at aP
      rw [div_le_iff₀ an];linarith
    have h1: (a0.card:ℝ)*a6≤ (n:ℝ)*H:=by
      have :=lD.trans hsum
      have hmul: (a0.card:ℝ)* (a6/ (n:ℝ))* (n:ℝ)=(a0.card:ℝ)*a6:=by field_simp
      nlinarith
    exact (le_div_iff₀ bq).mpr h1
  have ka:∀i∈J,∀j∈J,i∉a0→j∉a0→
      ∀σ∈S,σ.1 i≠j:=by
    intro i hi j hj hr ht σ hσ lz
    have hY:af i≤a6:=by
      by_contra aP;push Not at aP;exact hr (𝒜.mpr ⟨hi,aP⟩)
    have hZ:af j≤a6:=by
      by_contra aP;push Not at aP;exact ht (𝒜.mpr ⟨hj,aP⟩)
    let B:=J∪J.image σ⁻¹.1
    let G:=𝒞.filter fun β:Alt n=>β.1 x=i∧∀a∈J,β.1 a∉B
    have l4: (B.card:ℝ)≤16*𝒢 (n:ℝ):=by
      have h1:B.card≤J.card+ (J.image σ⁻¹.1).card:=𝓓 _ _
      have h2: (J.image σ⁻¹.1).card=J.card:=𝒴 _ σ⁻¹.1.injective
      have h3: (B.card:ℝ)≤2* (J.card:ℝ):=by exact_mod_cast (by omega :B.card≤2*J.card)
      unfold a4 at cf;linarith
    have lq: (J.card:ℝ)≤16*𝒢 (n:ℝ):=by unfold a4 at cf;linarith
    have ln:c_avoid/ (n:ℝ)≤μ G:=by
      have l0:Disjoint ({x}:Finset (Fin n)) J:=𝓱.mpr ct
      have dW:𝓙 (fun _:Fin n=>i) (({x}:Finset (Fin n)):Set (Fin n)):=by
        intro u hu v hv _;simp only [𝓒,𝓑] at hu hv;exact hu.trans hv.symm
      have ho:=cP (by omega) {x} J B l0 (by simp) lq l4 (fun _=>i) dW
      have lv:μ (𝒞.filter fun β:Alt n=>∀u∈ ({x}:Finset (Fin n)),β.1 u=i)=1/ (n:ℝ):=by
        convert bk (by omega) x i using 2;ext β;simp
      rw [lv] at ho
      have lC: (𝒞.filter fun β:Alt n=> (∀u∈ ({x}:Finset (Fin n)),β.1 u=i)∧∀a∈J,β.1 a∉B)=G:=by
        ext β;simp [G]
      rw [lC,mul_one_div] at ho;exact ho
    have ll:μ G≤ (af i+af j)/ (n:ℝ):=by
      let G1:=G.filter fun β=>β∉S
      let G2:=G.filter fun β=>σ*β∉S
      have hl:G⊆G1∪G2:=by
        intro β bW
        by_cases h1:β∈S
        · by_cases h2:σ*β∈S
          · exact absurd h2 (hz σ hσ β h1)
          · exact 𝒬 _ (𝒜.mpr ⟨bW,h2⟩)
        · exact 𝒵 _ (𝒜.mpr ⟨bW,h1⟩)
      have l5:G1⊆ (F\S).filter fun β=>β.1 x=i:=by
        intro β bW
        have ⟨hβG,dc⟩:=𝒜.mp bW
        have ⟨bP,hβa⟩:=(𝒜.mp hβG).2
        exact 𝒜.mpr ⟨𝒦.mpr ⟨𝒜.mpr ⟨𝒥 _,bP▸hi,
          fun a ha=>fun aW=>hβa a ha (𝒵 _ aW)⟩,dc⟩,bP⟩
      have l6:G2.image (fun β=>σ*β)⊆ (F\S).filter fun γ=>γ.1 x=j:=by
        intro γ d1
        obtain ⟨β,bW,rfl⟩:=𝒳.mp d1
        have ⟨hβG,dc⟩:=𝒜.mp bW
        have ⟨bP,hβa⟩:=(𝒜.mp hβG).2
        have hE: (σ*β).1 x=j:=by show σ.1 (β.1 x)=j;rw [bP,lz]
        refine 𝒜.mpr ⟨𝒦.mpr ⟨𝒜.mpr ⟨𝒥 _,hE▸hj, ?_⟩,dc⟩,hE⟩
        intro a ha aW
        have :β.1 a∈J.image σ⁻¹.1:=𝒳.mpr ⟨(σ*β).1 a,aW,by
          show σ⁻¹.1 (σ.1 (β.1 a))=β.1 a;exact (σ.1.symm_apply_apply _)⟩
        exact hβa a ha (𝒬 _ this)
      have kY:G2.card≤ ((F\S).filter fun γ=>γ.1 x=j).card:=by
        rw [←𝒴 G2 (mul_right_injective σ)]
        exact 𝒲 l6
      have hN:μ G1≤af i/ (n:ℝ):=by
        have :=aG l5;rw [hh i];field_simp;linarith
      have hR:μ G2≤af j/ (n:ℝ):=by
        have h2:μ G2≤μ ((F\S).filter fun γ=>γ.1 x=j):=by
          unfold μ;exact div_le_div_of_nonneg_right (by exact_mod_cast kY) ei.le
        rw [hh j];field_simp;linarith
      calc μ G≤μ (G1∪G2):=aG hl
        _≤μ G1+μ G2:=b6 _ _
        _≤ (af i+af j)/ (n:ℝ):=by rw [add_div];linarith
    have lN:2*a6<c_avoid:=by
      unfold a6 a3
      have hc:=ak
      have lW:c_avoid≤1:=by unfold c_avoid;exact 𝔮.mpr (by norm_num)
      nlinarith
    have l7:c_avoid/ (n:ℝ)≤2*a6/ (n:ℝ):=by
      refine ln.trans (ll.trans ?_)
      exact div_le_div_of_nonneg_right (by linarith) an.le
    rw [div_le_div_iff_of_pos_right an] at l7
    linarith
  let aa:ℝ:=(40000:ℝ)/ ((c_avoid*a3)^2* (n:ℝ)^ ((1:ℝ)/4))
  have d6: (0:ℝ)< (n:ℝ)-1:=by
    have : (100000000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  have dS:0≤aa:=div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (𝕸 an.le _))
  have lL:2≤J.card:=by
    have l2: (10000:ℝ)≤𝒢 (n:ℝ):=by
      have : (100000000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
      calc (10000:ℝ)=𝒢 (100000000:ℝ):=by
            rw [show (100000000:ℝ)=10000^2 by norm_num,𝓸 (by norm_num)]
        _≤𝒢 (n:ℝ):=𝓬 this
    have : (2:ℝ)≤ (J.card:ℝ):=by unfold a2 at lr;linarith
    exact_mod_cast this
  have lM:J.card+4≤n:=by
    have l2: (10000:ℝ)≤𝒢 (n:ℝ):=by
      have : (100000000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
      calc (10000:ℝ)=𝒢 (100000000:ℝ):=by
            rw [show (100000000:ℝ)=10000^2 by norm_num,𝓸 (by norm_num)]
        _≤𝒢 (n:ℝ):=𝓬 this
    have : (J.card:ℝ)+4≤ (n:ℝ):=by unfold a4 at cf;nlinarith
    exact_mod_cast this
  have ih:∀i∈J,∀j∈J,∀k∈J,j≠k→i∉a0→
      μ (S.filter fun σ=>σ.1 x=k∧σ.1 i=j)≤aa/ ((n:ℝ)* ((n:ℝ)-1)):=by
    intro i hi j hj k hk aN hr
    have hY:af i≤a6:=by
      by_contra aP;push Not at aP;exact hr (𝒜.mpr ⟨hi,aP⟩)
    have ar:x≠i:=fun h=>ct (h▸hi)
    let ab:=𝒞.filter fun σ:Alt n=>σ.1 x=k∧σ.1 i=j
    let hT:=𝒞.filter fun γ:Alt n=>γ.1 x=j
    let C:=S.filter fun γ=>γ.1 x=j
    let Z (T:Finset (Fin n)):ℝ:=
      ((C.filter fun γ=>∀a∈J,γ.1 a∉ ({j}:Finset (Fin n))∪T).card:ℝ)/ (hT.card:ℝ)
    have h6:∀σ∈S.filter (fun σ=>σ.1 x=k∧σ.1 i=j),Z ((J.erase i).image σ.1)≤a6:=by
      intro σ hσ
      have ⟨hσS,hσx,hσi⟩:=𝒜.mp hσ
      let T:=(J.erase i).image σ.1
      have h7:J.image σ.1=({j}:Finset (Fin n))∪T:=by
        ext y;simp only [T,𝒳,𝓋,𝒿,𝓧]
        constructor
        · rintro ⟨a,ha,rfl⟩
          by_cases hU:a=i
          · exact Or.inl (hU▸hσi)
          · exact Or.inr ⟨a,⟨hU,ha⟩,rfl⟩
        · rintro (rfl | ⟨a,⟨_,ha⟩,rfl⟩)
          · exact ⟨i,hi,hσi⟩
          · exact ⟨a,ha,rfl⟩
      let da:=C.filter fun γ=>∀a∈J,γ.1 a∉ ({j}:Finset (Fin n))∪T
      have eD:da.image (fun γ=>σ⁻¹*γ)⊆ (F\S).filter fun β=>β.1 x=i:=by
        intro β bW
        obtain ⟨γ,d1,rfl⟩:=𝒳.mp bW
        have ⟨hγC,hγav⟩:=𝒜.mp d1
        have ⟨hγS,hγx⟩:=𝒜.mp hγC
        have bP: (σ⁻¹*γ).1 x=i:=by
          show σ.1⁻¹ (γ.1 x)=i
          rw [hγx,←hσi];simp
        have dc:σ⁻¹*γ∉S:=fun aW=>hz σ hσS (σ⁻¹*γ) aW (by simpa using hγS)
        refine 𝒜.mpr ⟨𝒦.mpr ⟨𝒜.mpr ⟨𝒥 _,bP▸hi, ?_⟩,dc⟩,bP⟩
        intro a ha aW
        have ea:γ.1 a∈J.image σ.1:=by
          refine 𝒳.mpr ⟨(σ⁻¹*γ).1 a,aW, ?_⟩
          show σ.1 (σ.1⁻¹ (γ.1 a))=γ.1 a;simp
        rw [h7] at ea
        exact hγav a ha ea
      have eA:da.card≤ ((F\S).filter fun β=>β.1 x=i).card:=by
        rw [←𝒴 da (mul_right_injective σ⁻¹)]
        exact 𝒲 eD
      have fw: (hT.card:ℝ)=((𝒞.filter fun β:Alt n=>β.1 x=i).card:ℝ):=by
        rw [dP j,dP i]
      have hle:Z T≤af i:=by
        dsimp only [Z,af]
        rw [fw]
        exact div_le_div_of_nonneg_right (by exact_mod_cast eA) (𝒸 _)
      exact hle.trans hY
    let U:Finset (Fin n):={x,i}
    let f:Fin n→Fin n:=𝓏 (fun _=>k) i j
    have eC:Disjoint U (J.erase i):=by
      rw [𝒹];intro u hu
      simp only [U,𝓆,𝒿] at hu
      rcases hu with ba | bc
      · rw [ba];exact fun h=>ct (𝔎 h)
      · rw [bc];exact 𝔄 i J
    have dW:𝓙 f (U:Set (Fin n)):=by
      intro u hu v hv aS
      simp only [U,𝓵,𝓒,𝓴,𝓑] at hu hv
      rcases hu with ba | bc<;>rcases hv with eb | ec
      · exact ba.trans eb.symm
      · rw [ba,ec] at aS;simp [f,ar] at aS;exact absurd aS.symm aN
      · rw [bc,eb] at aS;simp [f,ar] at aS;exact absurd aS aN
      · exact bc.trans ec.symm
    have h0:U.card=2:=𝓨 ar
    have h8:U.image f={j,k}:=by
      ext y;simp [U,f,ar];tauto
    have es:ab=𝒞.filter fun σ:Alt n=>∀u∈U,σ.1 u=f u:=by
      ext σ;simp only [ab,U,f,𝒜,𝒥,true_and,𝓆,𝒿]
      constructor
      · rintro ⟨h1,h2⟩ u (rfl | rfl)
        · simp [ar,h1]
        · simp [h2]
      · intro h
        exact ⟨by simpa [ar] using h x (Or.inl rfl),by simpa using h i (Or.inr rfl)⟩
    have l3:S.filter (fun σ=>σ.1 x=k∧σ.1 i=j)⊆
        ab.filter fun σ=>Z ((J.erase i).image σ.1)≤a6:=by
      intro σ hσ
      exact 𝒜.mpr ⟨𝒜.mpr ⟨𝒥 _,(𝒜.mp hσ).2⟩,h6 σ hσ⟩
    have df:=eE U (J.erase i) f eC dW (by rw [h0,𝔊 hi];omega)
      (fun T=>Z T≤a6)
    dsimp only at df
    rw [←es,h8] at df
    have h5:n-2≤ (𝒞\ ({j,k}:Finset (Fin n))).card:=by
      rw [𝓍,𝓖,𝓛,𝓚,𝓨 aN]
    have lx: ((J.erase i).card:ℝ)≤a4*𝒢 (n:ℝ):=by
      have : (J.erase i).card≤J.card:=𝔁
      exact le_trans (by exact_mod_cast this) cf
    have h9:=eg hn hF x j J {j} (𝒞\ {j,k}) (J.erase i).card
      ct cf (by simp) h5 lx C (fun γ d1=> (𝒜.mp d1).2) (hB j hj)
    have dN:μ ab=1/ ((n:ℝ)* ((n:ℝ)-1)):=bQ (by omega) ar aN.symm
    have ey:μ (S.filter fun σ=>σ.1 x=k∧σ.1 i=j)/μ ab≤aa:=by
      have h1:μ (S.filter fun σ=>σ.1 x=k∧σ.1 i=j)/μ ab≤
          ((ab.filter fun σ=>Z ((J.erase i).image σ.1)≤a6).card:ℝ)/ (ab.card:ℝ):=by
        unfold μ
        rw [div_div_div_cancel_right₀ ei.ne']
        exact div_le_div_of_nonneg_right (by exact_mod_cast 𝒲 l3) (𝒸 _)
      exact h1.trans (df.le.trans h9)
    have ek:0<μ ab:=by rw [dN];exact div_pos zero_lt_one (mul_pos an d6)
    have :=(div_le_iff₀ ek).mp ey
    rw [dN] at this
    linarith [show aa* (1/ ((n:ℝ)* ((n:ℝ)-1)))=aa/ ((n:ℝ)* ((n:ℝ)-1)) by ring]
  have iv:∀i∈J,∀j∈J,∀k∈J,j≠k→j∉a0→
      μ (S.filter fun σ=>σ.1 x=k∧σ.1 i=j)≤aa/ ((n:ℝ)* ((n:ℝ)-1)):=by
    intro i hi j hj k hk aN ht
    have hZ:af j≤a6:=by
      by_contra aP;push Not at aP;exact ht (𝒜.mpr ⟨hj,aP⟩)
    have ar:x≠i:=fun h=>ct (h▸hi)
    let S_inv:=(S.filter fun σ=>σ.1 x=k∧σ.1 i=j).image (·⁻¹)
    let ab:=𝒞.filter fun τ:Alt n=>τ.1 k=x∧τ.1 j=i
    let hS:=𝒞.filter fun γ:Alt n=>γ.1 x=i
    let C:=S.filter fun γ=>γ.1 x=i
    let A:=(J.erase j).erase k
    let Z (T:Finset (Fin n)):ℝ:=
      ((C.filter fun γ=>∀a∈J,γ.1 a∉ ({x,i}:Finset (Fin n))∪T).card:ℝ)/ (hS.card:ℝ)
    have h6:∀τ∈S_inv,Z (A.image τ.1)≤a6:=by
      intro τ ej
      obtain ⟨σ,hσ,rfl⟩:=𝒳.mp ej
      have ⟨hσS,hσx,hσi⟩:=𝒜.mp hσ
      let T:=A.image σ⁻¹.1
      have h7:J.image σ⁻¹.1=({x,i}:Finset (Fin n))∪T:=by
        ext y;simp only [T,A,𝒳,𝓋,𝓆,
          𝒿,𝓧]
        constructor
        · rintro ⟨a,ha,rfl⟩
          by_cases hX:a=k
          · exact Or.inl (Or.inl (by rw [hX,←hσx];show σ.1⁻¹ (σ.1 x)=x;simp))
          · by_cases hV:a=j
            · exact Or.inl (Or.inr (by rw [hV,←hσi];show σ.1⁻¹ (σ.1 i)=i;simp))
            · exact Or.inr ⟨a,⟨hX,hV,ha⟩,rfl⟩
        · rintro ((lK | lJ) | ⟨a,⟨_,_,ha⟩,rfl⟩)
          · exact ⟨k,hk,by rw [lK,←hσx];show σ.1⁻¹ (σ.1 x)=x;simp⟩
          · exact ⟨j,hj,by rw [lJ,←hσi];show σ.1⁻¹ (σ.1 i)=i;simp⟩
          · exact ⟨a,ha,rfl⟩
      let da:=C.filter fun γ=>∀a∈J,γ.1 a∉ ({x,i}:Finset (Fin n))∪T
      have eD:da.image (fun γ=>σ*γ)⊆ (F\S).filter fun β=>β.1 x=j:=by
        intro β bW
        obtain ⟨γ,d1,rfl⟩:=𝒳.mp bW
        have ⟨hγC,hγav⟩:=𝒜.mp d1
        have ⟨hγS,hγx⟩:=𝒜.mp hγC
        have bP: (σ*γ).1 x=j:=by show σ.1 (γ.1 x)=j;rw [hγx,hσi]
        have dc:σ*γ∉S:=fun aW=>hz σ hσS γ hγS aW
        refine 𝒜.mpr ⟨𝒦.mpr ⟨𝒜.mpr ⟨𝒥 _,bP▸hj, ?_⟩,dc⟩,bP⟩
        intro a ha aW
        have ea:γ.1 a∈J.image σ⁻¹.1:=by
          refine 𝒳.mpr ⟨(σ*γ).1 a,aW, ?_⟩
          show σ.1⁻¹ (σ.1 (γ.1 a))=γ.1 a;simp
        rw [h7] at ea
        exact hγav a ha ea
      have eA:da.card≤ ((F\S).filter fun β=>β.1 x=j).card:=by
        rw [←𝒴 da (mul_right_injective σ)]
        exact 𝒲 eD
      have fw: (hS.card:ℝ)=((𝒞.filter fun β:Alt n=>β.1 x=j).card:ℝ):=by
        rw [dP i,dP j]
      have hle:Z T≤af j:=by
        dsimp only [Z,af]
        rw [fw]
        exact div_le_div_of_nonneg_right (by exact_mod_cast eA) (𝒸 _)
      exact hle.trans hZ
    let U:Finset (Fin n):={k,j}
    let f:Fin n→Fin n:=𝓏 (fun _=>x) j i
    have dL:k≠j:=aN.symm
    have eC:Disjoint U A:=by
      rw [𝒹];intro u hu
      simp only [U,𝓆,𝒿] at hu
      rcases hu with ba | bc
      · rw [ba];exact 𝔄 k _
      · rw [bc];exact fun h=>𝔄 j J (𝔎 h)
    have dW:𝓙 f (U:Set (Fin n)):=by
      intro u hu v hv aS
      simp only [U,𝓵,𝓒,𝓴,𝓑] at hu hv
      rcases hu with ba | bc<;>rcases hv with eb | ec
      · exact ba.trans eb.symm
      · rw [ba,ec] at aS;simp [f,dL] at aS;exact absurd aS ar
      · rw [bc,eb] at aS;simp [f,dL] at aS;exact absurd aS.symm ar
      · exact bc.trans ec.symm
    have h0:U.card=2:=𝓨 dL
    have h8:U.image f={x,i}:=by
      ext y;simp [U,f,dL]
    have es:ab=𝒞.filter fun τ:Alt n=>∀u∈U,τ.1 u=f u:=by
      ext τ;simp only [ab,U,f,𝒜,𝒥,true_and,𝓆,𝒿]
      constructor
      · rintro ⟨h1,h2⟩ u (ba | bc)
        · rw [ba];simp [dL,h1]
        · rw [bc];simp [h2]
      · intro h
        exact ⟨by simpa [dL] using h k (Or.inl rfl),by simpa using h j (Or.inr rfl)⟩
    have kW:S_inv⊆ab.filter fun τ=>Z (A.image τ.1)≤a6:=by
      intro τ ej
      obtain ⟨σ,hσ,rfl⟩:=𝒳.mp ej
      have ⟨_,hσx,hσi⟩:=𝒜.mp hσ
      refine 𝒜.mpr ⟨𝒜.mpr ⟨𝒥 _, ?_, ?_⟩,h6 σ⁻¹ ej⟩
      · show σ.1⁻¹ k=x;rw [←hσx];simp
      · show σ.1⁻¹ j=i;rw [←hσi];simp
    have lk:A.card≤J.card:=(𝔁).trans 𝔁
    have df:=eE U A f eC dW (by rw [h0];omega) (fun T=>Z T≤a6)
    dsimp only at df
    rw [←es,h8] at df
    have h5:n-2≤ (𝒞\ ({x,i}:Finset (Fin n))).card:=by
      rw [𝓍,𝓖,𝓛,𝓚,𝓨 ar]
    have h9:=eg hn hF x i J {x,i} (𝒞\ {x,i}) A.card
      ct cf (by rw [𝓨 ar]) h5 (le_trans (by exact_mod_cast lk) cf)
      C (fun γ d1=> (𝒜.mp d1).2) (hB i hi)
    have dN:μ ab=1/ ((n:ℝ)* ((n:ℝ)-1)):=bQ (by omega) dL ar
    have kX:S_inv.card=(S.filter fun σ=>σ.1 x=k∧σ.1 i=j).card:=
      𝒴 _ inv_injective
    have la:μ S_inv=μ (S.filter fun σ=>σ.1 x=k∧σ.1 i=j):=by
      unfold μ;rw [kX]
    have ey:μ S_inv/μ ab≤aa:=by
      have h1:μ S_inv/μ ab≤ ((ab.filter fun τ=>Z (A.image τ.1)≤a6).card:ℝ)/ (ab.card:ℝ):=by
        unfold μ
        rw [div_div_div_cancel_right₀ ei.ne']
        exact div_le_div_of_nonneg_right (by exact_mod_cast 𝒲 kW) (𝒸 _)
      exact h1.trans (df.le.trans h9)
    have ek:0<μ ab:=by rw [dN];exact div_pos zero_lt_one (mul_pos an d6)
    have :=(div_le_iff₀ ek).mp ey
    rw [dN,la] at this
    linarith [show aa* (1/ ((n:ℝ)* ((n:ℝ)-1)))=aa/ ((n:ℝ)* ((n:ℝ)-1)) by ring]
  let T1:=(J×ˢ a0)×ˢ J
  let T2:=(a0×ˢ J)×ˢ J
  let T3:=(a0×ˢ a0)×ˢ J
  have hl: (S\F).filter (fun σ=>σ.1 x∈J)⊆
      (T1.biUnion fun p=>S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.1∉a0)∪
      ((T2.biUnion fun p=>S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.2∉a0)∪
       (T3.biUnion fun p=>S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2)):=by
    intro σ hσ
    have ⟨hσSF,hσxJ⟩:=𝒜.mp hσ
    have ⟨hσS,hσnF⟩:=𝒦.mp hσSF
    have hex:∃i∈J,σ.1 i∈J:=by
      by_contra hJ;push Not at hJ
      exact hσnF (𝒜.mpr ⟨𝒥 _,hσxJ,hJ⟩)
    obtain ⟨i,hi,hH⟩:=hex
    by_cases cr:i∈a0
    · by_cases bS:σ.1 i∈a0
      · refine 𝒬 _ (𝒬 _ ?_)
        exact 𝒷.mpr ⟨((i,σ.1 i),σ.1 x),
          𝒱.mpr ⟨𝒱.mpr ⟨cr,bS⟩,hσxJ⟩,
          𝒜.mpr ⟨hσS,rfl,rfl⟩⟩
      · refine 𝒬 _ (𝒵 _ ?_)
        exact 𝒷.mpr ⟨((i,σ.1 i),σ.1 x),
          𝒱.mpr ⟨𝒱.mpr ⟨cr,hH⟩,hσxJ⟩,
          𝒜.mpr ⟨hσS,rfl,rfl,bS⟩⟩
    · by_cases bS:σ.1 i∈a0
      · refine 𝒵 _ ?_
        exact 𝒷.mpr ⟨((i,σ.1 i),σ.1 x),
          𝒱.mpr ⟨𝒱.mpr ⟨hi,bS⟩,hσxJ⟩,
          𝒜.mpr ⟨hσS,rfl,rfl,cr⟩⟩
      · exact absurd rfl (ka i hi (σ.1 i) hH cr bS σ hσS)
  have lg:∀p∈T1,
      μ (S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.1∉a0)≤
        aa/ ((n:ℝ)* ((n:ℝ)-1)):=by
    intro p hp
    have ⟨hp1,hk⟩:=𝒱.mp hp
    have ⟨hi,bS⟩:=𝒱.mp hp1
    have hj:p.1.2∈J:=(𝒜.mp bS).1
    by_cases cr:p.1.1∈a0
    · have ca:S.filter (fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.1∉a0)= ∅ :=by
        ext σ;simp [cr]
      rw [ca];simp [μ];exact div_nonneg dS (mul_pos an d6).le
    · by_cases aN:p.1.2=p.2
      · have ca:S.filter (fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.1∉a0)= ∅ :=by
          ext σ;simp only [𝒜,𝒽,iff_false]
          rintro ⟨_,h1,h2,_⟩
          exact (fun h:x=p.1.1=>ct (h▸hi)) (σ.1.injective (h1.trans (aN.symm.trans h2.symm)))
        rw [ca];simp [μ];exact div_nonneg dS (mul_pos an d6).le
      · refine le_trans (aG fun σ hσ=> ?_) (ih p.1.1 hi p.1.2 hj p.2 hk aN cr)
        have ⟨h1,h2,h3,_⟩:=𝒜.mp hσ
        exact 𝒜.mpr ⟨h1,h2,h3⟩
  have lh:∀p∈T2,
      μ (S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.2∉a0)≤
        aa/ ((n:ℝ)* ((n:ℝ)-1)):=by
    intro p hp
    have ⟨hp1,hk⟩:=𝒱.mp hp
    have ⟨cr,hj⟩:=𝒱.mp hp1
    have hi:p.1.1∈J:=(𝒜.mp cr).1
    by_cases bS:p.1.2∈a0
    · have ca:S.filter (fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.2∉a0)= ∅ :=by
        ext σ;simp [bS]
      rw [ca];simp [μ];exact div_nonneg dS (mul_pos an d6).le
    · by_cases aN:p.1.2=p.2
      · have ca:S.filter (fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.2∉a0)= ∅ :=by
          ext σ;simp only [𝒜,𝒽,iff_false]
          rintro ⟨_,h1,h2,_⟩
          exact (fun h:x=p.1.1=>ct (h▸hi)) (σ.1.injective (h1.trans (aN.symm.trans h2.symm)))
        rw [ca];simp [μ];exact div_nonneg dS (mul_pos an d6).le
      · refine le_trans (aG fun σ hσ=> ?_) (iv p.1.1 hi p.1.2 hj p.2 hk aN bS)
        have ⟨h1,h2,h3,_⟩:=𝒜.mp hσ
        exact 𝒜.mpr ⟨h1,h2,h3⟩
  have lj:∀p∈T3,
      μ (S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2)≤1/ ((n:ℝ)* ((n:ℝ)-1)):=by
    intro p hp
    have hi:p.1.1∈J:=(𝒜.mp (𝒱.mp (𝒱.mp hp).1).1).1
    have ar:x≠p.1.1:=fun h=>ct (h▸hi)
    by_cases aN:p.1.2=p.2
    · have ca:S.filter (fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2)= ∅ :=by
        ext σ;simp only [𝒜,𝒽,iff_false]
        rintro ⟨_,h1,h2⟩;exact ar (σ.1.injective (h1.trans (aN.symm.trans h2.symm)))
      rw [ca];simp only [μ,𝓫,𝔏,zero_div]
      exact div_nonneg zero_le_one (mul_pos an d6).le
    · refine le_trans (aG fun σ hσ=>𝒜.mpr ⟨𝒥 _,(𝒜.mp hσ).2⟩) ?_
      rw [bQ (by omega) ar (Ne.symm aN)]
  have hN:μ (T1.biUnion fun p=>S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.1∉a0)≤
      (a0.card:ℝ)* (J.card:ℝ)^2*aa/ ((n:ℝ)* ((n:ℝ)-1)):=by
    refine (b5 _ _).trans ((𝒯 lg).trans ?_)
    rw [𝒩,nsmul_eq_mul];simp only [T1,𝓘];push_cast;ring_nf;rfl
  have hR:μ (T2.biUnion fun p=>S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.2∉a0)≤
      (a0.card:ℝ)* (J.card:ℝ)^2*aa/ ((n:ℝ)* ((n:ℝ)-1)):=by
    refine (b5 _ _).trans ((𝒯 lh).trans ?_)
    rw [𝒩,nsmul_eq_mul];simp only [T2,𝓘];push_cast;ring_nf;rfl
  have lG:μ (T3.biUnion fun p=>S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2)≤
      (a0.card:ℝ)^2* (J.card:ℝ)/ ((n:ℝ)* ((n:ℝ)-1)):=by
    refine (b5 _ _).trans ((𝒯 lj).trans ?_)
    rw [𝒩,nsmul_eq_mul];simp only [T3,𝓘];push_cast;ring_nf;rfl
  have hM: (n:ℝ)/2≤ (n:ℝ)-1:=by
    have : (100000000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  have lP:0≤H:=bt _
  have l8:2* ((a0.card:ℝ)* (J.card:ℝ)^2*aa/ ((n:ℝ)* ((n:ℝ)-1)))≤H/8:=by
    have lA: (J.card:ℝ)^2≤a4^2* (n:ℝ):=by nlinarith [cf,hC]
    have lV:2* ((a0.card:ℝ)* (J.card:ℝ)^2*aa)≤
        2* (((n:ℝ)*H/a6)* (a4^2* (n:ℝ))*aa):=by
      have h1:=mul_le_mul hA lA (sq_nonneg _) (by have :=bq;positivity)
      have h2:=mul_le_mul_of_nonneg_right h1 dS
      linarith
    have eB:0< (n:ℝ)* ((n:ℝ)-1):=by nlinarith
    have hdiv:2* ((a0.card:ℝ)* (J.card:ℝ)^2*aa/ ((n:ℝ)* ((n:ℝ)-1)))≤
        4* (a4^2/a6)*aa*H:=by
      rw [show 2* ((a0.card:ℝ)* (J.card:ℝ)^2*aa/ ((n:ℝ)* ((n:ℝ)-1)))=
        2* ((a0.card:ℝ)* (J.card:ℝ)^2*aa)/ ((n:ℝ)* ((n:ℝ)-1)) by ring]
      rw [div_le_iff₀ eB]
      have lR:2* (((n:ℝ)*H/a6)* (a4^2* (n:ℝ))*aa)=
          (4* (a4^2/a6)*aa*H)* ((n:ℝ)* ((n:ℝ)/2)):=by ring
      have lI:0≤4* (a4^2/a6)*aa*H:=by have :=bq;unfold a4;positivity
      have h3: (4* (a4^2/a6)*aa*H)* ((n:ℝ)* ((n:ℝ)/2))≤
          (4* (a4^2/a6)*aa*H)* ((n:ℝ)* ((n:ℝ)-1)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM an.le) lI
      linarith
    have lO:4* (a4^2/a6)*aa≤1/8:=by
      dsimp only [aa]
      have :4* (a4^2/a6)* ((40000:ℝ)/ ((c_avoid*a3)^2* (n:ℝ)^ ((1:ℝ)/4)))=
          2* ((40000:ℝ)* (2*a4^2/a6)/ ((c_avoid*a3)^2* (n:ℝ)^ ((1:ℝ)/4))):=by ring
      linarith
    nlinarith
  have ld: (a0.card:ℝ)^2* (J.card:ℝ)/ ((n:ℝ)* ((n:ℝ)-1))≤H/8:=by
    have lf: (a0.card:ℝ)≤ (a6/ (16*a4))*𝒢 (n:ℝ):=by
      have h1: (n:ℝ)*H/a6≤ (n:ℝ)* ((a6^2/ (16*a4))/𝒢 (n:ℝ))/a6:=by
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left kZ an.le) bq.le
      have h2: (n:ℝ)* ((a6^2/ (16*a4))/𝒢 (n:ℝ))/a6=
          (a6/ (16*a4))*𝒢 (n:ℝ):=by
        have ly:=bq.ne'
        have lU:=l9.ne'
        have lB:a4≠0:=by unfold a4;norm_num
        field_simp
        nlinarith [hC]
      linarith
    have eB:0< (n:ℝ)* ((n:ℝ)-1):=by nlinarith
    rw [div_le_iff₀ eB]
    have h1: (a0.card:ℝ)* (J.card:ℝ)≤ (a6/16)* (n:ℝ):=by
      have lS:=mul_le_mul lf cf (𝒸 _) (by have :=bq;unfold a4;positivity)
      have lB:a4≠0:=by unfold a4;norm_num
      have lT: (a6/ (16*a4))*𝒢 (n:ℝ)* (a4*𝒢 (n:ℝ))=
          (a6/16)* (n:ℝ):=by
        field_simp;rw [𝓾 an.le]
      linarith
    have h2: (a0.card:ℝ)^2* (J.card:ℝ)≤ ((n:ℝ)*H/a6)* ((a6/16)* (n:ℝ)):=by
      rw [sq,mul_assoc]
      exact mul_le_mul hA h1 (by positivity) (by have :=bq;positivity)
    have h3: ((n:ℝ)*H/a6)* ((a6/16)* (n:ℝ))=(H/8)* ((n:ℝ)* ((n:ℝ)/2)):=by
      have ly:=bq.ne';field_simp;ring
    have h4: (H/8)* ((n:ℝ)* ((n:ℝ)/2))≤ (H/8)* ((n:ℝ)* ((n:ℝ)-1)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM an.le) (by linarith)
    linarith
  have lF:μ ((S\F).filter fun σ=>σ.1 x∈J)≤
      μ (T1.biUnion fun p=>S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.1∉a0)+
      (μ (T2.biUnion fun p=>S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2∧p.1.2∉a0)+
       μ (T3.biUnion fun p=>S.filter fun σ=>σ.1 x=p.2∧σ.1 p.1.1=p.1.2)):=
    (aG hl).trans ((b6 _ _).trans (add_le_add le_rfl (b6 _ _)))
  have kc:μ ((S\F).filter fun σ=>σ.1 x∈J)≤
      2* ((a0.card:ℝ)* (J.card:ℝ)^2*aa/ ((n:ℝ)* ((n:ℝ)-1)))+
      (a0.card:ℝ)^2* (J.card:ℝ)/ ((n:ℝ)* ((n:ℝ)-1)):=by
    have h1:=lF.trans (add_le_add hN (add_le_add hR lG))
    have h2: (a0.card:ℝ)* (J.card:ℝ)^2*aa/ ((n:ℝ)* ((n:ℝ)-1))+
        ((a0.card:ℝ)* (J.card:ℝ)^2*aa/ ((n:ℝ)* ((n:ℝ)-1))+
         (a0.card:ℝ)^2* (J.card:ℝ)/ ((n:ℝ)* ((n:ℝ)-1)))=
        2* ((a0.card:ℝ)* (J.card:ℝ)^2*aa/ ((n:ℝ)* ((n:ℝ)-1)))+
        (a0.card:ℝ)^2* (J.card:ℝ)/ ((n:ℝ)* ((n:ℝ)-1)):=by ring
    exact h2▸h1
  have lb:μ ((S\F).filter fun σ=>σ.1 x∈J)≤H/8+H/8:=
    kc.trans (add_le_add l8 ld)
  have l1:H/8+H/8=H/4:=by ring
  exact l1▸lb
end MainProof
section OutsideTargets
private lemma eF {n:ℕ} (hn:100000≤n)
    (S:Finset (Alt n)) (es:ProdFree (S:Set (Alt n)))
    (x:Fin n) (J:Finset (Fin n)) (aW:x∉J)
    (bc: (J.card:ℝ)≤a4*𝒢 (n:ℝ))
    (σ:Alt n) (hσ:σ∈S) (hy:σ.1 x∉J)
    (i k:Fin n) (hi:i∈J) (hk:k∈J):
    let F:=𝒞.filter fun π:Alt n=>π.1 x∈J∧∀a∈J,π.1 a∉J
    let Q:=F\S
    let y:=σ.1 x
    let z:=σ⁻¹.1 k
    z≠x∧
      ((c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=k∧π.1 i=y)∨
       (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=i∧π.1 z=x)):=by
  classical
  intro F Q y z
  have a0:z≠x:=by
    intro h
    have :σ.1 x=k:=by
      have h1:σ.1 z=k:=σ.1.apply_symm_apply k
      rwa [h] at h1
    exact hy (this▸hk)
  have aS:i≠x:=fun h=>aW (h▸hi)
  let U:Finset (Fin n):={x,z}
  let A:Finset (Fin n):=(J∪J.image σ⁻¹.1).erase z
  let f:Fin n→Fin n:=𝓏 (fun _=>i) z x
  have ey:x∉J∪J.image σ⁻¹.1:=by
    intro hx
    rcases 𝓋.mp hx with h1 | h2
    · exact aW h1
    · obtain ⟨a,ha,ea⟩:=𝒳.mp h2
      have :σ.1 x=a:=by rw [←ea];exact σ.1.apply_symm_apply a
      exact hy (this▸ha)
  have d1:Disjoint U A:=by
    rw [𝒹];intro u hu
    simp only [U,𝓆,𝒿] at hu
    rcases hu with an | ar
    · rw [an];exact fun h=>ey (𝔎 h)
    · rw [ar];exact 𝔄 z _
  have dW:𝓙 f (U:Set (Fin n)):=by
    intro u hu v hv aN
    simp only [U,𝓵,𝓒,𝓴,𝓑] at hu hv
    rcases hu with an | ar<;>rcases hv with ca | cf
    · exact an.trans ca.symm
    · rw [an,cf] at aN;simp [f,a0.symm] at aN;exact absurd aN aS
    · rw [ar,ca] at aN;simp [f,a0.symm] at aN;exact absurd aN.symm aS
    · exact ar.trans cf.symm
  have da: (A.card:ℝ)≤16*𝒢 (n:ℝ):=by
    have h1:A.card≤ (J∪J.image σ⁻¹.1).card:=𝔁
    have h2: (J∪J.image σ⁻¹.1).card≤J.card+ (J.image σ⁻¹.1).card:=𝓓 _ _
    have h3: (J.image σ⁻¹.1).card=J.card:=𝒴 _ σ⁻¹.1.injective
    have h4: (A.card:ℝ)≤2* (J.card:ℝ):=by exact_mod_cast (by omega :A.card≤2*J.card)
    unfold a4 at bc;linarith
  have dP: (J.card:ℝ)≤16*𝒢 (n:ℝ):=by unfold a4 at bc;linarith
  let G:=𝒞.filter fun β:Alt n=> (∀u∈U,β.1 u=f u)∧∀a∈A,β.1 a∉J
  have dN:c_avoid/ ((n:ℝ)* ((n:ℝ)-1))≤μ G:=by
    have bS:=cP hn U A J d1 (by rw [𝓨 a0.symm]) da dP f dW
    have ec:μ (𝒞.filter fun β:Alt n=>∀u∈U,β.1 u=f u)=1/ ((n:ℝ)* ((n:ℝ)-1)):=by
      have heq: (𝒞.filter fun β:Alt n=>∀u∈U,β.1 u=f u)=
          𝒞.filter fun β:Alt n=>β.1 x=i∧β.1 z=x:=by
        ext β;simp only [U,f,𝒜,𝒥,true_and,𝓆,𝒿]
        constructor
        · intro h;exact ⟨by simpa [a0.symm] using h x (Or.inl rfl),by simpa using h z (Or.inr rfl)⟩
        · rintro ⟨h1,h2⟩ u (an | ar)
          · rw [an];simp [a0.symm,h1]
          · rw [ar];simp [h2]
      rw [heq,bQ (by omega) a0.symm aS]
    rw [ec,mul_one_div] at bS
    exact bS
  let G1:=G.filter fun β=>β∉S
  let G2:=G.filter fun β=>σ*β⁻¹∉S
  have eb:G⊆G1∪G2:=by
    intro β aa
    by_cases h1:β∈S
    · by_cases h2:σ*β⁻¹∈S
      · exact absurd (by simpa using hσ) (es (σ*β⁻¹) h2 β h1)
      · exact 𝒬 _ (𝒜.mpr ⟨aa,h2⟩)
    · exact 𝒵 _ (𝒜.mpr ⟨aa,h1⟩)
  have ba:∀β∈G,β.1 x=i∧β.1 z=x∧∀a∈J∪J.image σ⁻¹.1,β.1 a∉J:=by
    intro β aa
    have ⟨hβU,hβA⟩:=(𝒜.mp aa).2
    have ab:β.1 x=i:=by simpa [U,f,a0.symm] using hβU x (by simp [U])
    have af:β.1 z=x:=by simpa [U,f] using hβU z (by simp [U])
    refine ⟨ab,af,fun a ha=> ?_⟩
    by_cases bW:a=z
    · rw [bW,af];exact aW
    · exact hβA a (𝓧.mpr ⟨bW,ha⟩)
  have dc:G1⊆Q.filter fun π=>π.1 x=i∧π.1 z=x:=by
    intro β aa
    have ⟨hβG,hβnS⟩:=𝒜.mp aa
    obtain ⟨ab,af,aP⟩:=ba β hβG
    exact 𝒜.mpr ⟨𝒦.mpr ⟨𝒜.mpr ⟨𝒥 _,
      ab▸hi,fun a ha=>aP a (𝒵 _ ha)⟩,hβnS⟩,ab,af⟩
  have df:G2.image (fun β=>σ*β⁻¹)⊆Q.filter fun π=>π.1 x=k∧π.1 i=y:=by
    intro α eA
    obtain ⟨β,aa,rfl⟩:=𝒳.mp eA
    have ⟨hβG,hαnS⟩:=𝒜.mp aa
    obtain ⟨ab,af,aP⟩:=ba β hβG
    have bP: (σ*β⁻¹).1 x=k:=by
      show σ.1 (β⁻¹.1 x)=k
      have h1:β⁻¹.1 x=z:=by rw [←af];exact β.1.symm_apply_apply z
      rw [h1];exact σ.1.apply_symm_apply k
    have ej: (σ*β⁻¹).1 i=y:=by
      show σ.1 (β⁻¹.1 i)=σ.1 x
      have h1:β⁻¹.1 i=x:=by rw [←ab];exact β.1.symm_apply_apply x
      rw [h1]
    refine 𝒜.mpr ⟨𝒦.mpr ⟨𝒜.mpr ⟨𝒥 _,
      bP▸hk, ?_⟩,hαnS⟩,bP,ej⟩
    intro a ha ei
    have hu:β⁻¹.1 a∈J.image σ⁻¹.1:=
      𝒳.mpr ⟨(σ*β⁻¹).1 a,ei,by show σ⁻¹.1 (σ.1 (β⁻¹.1 a))=β⁻¹.1 a;exact σ.1.symm_apply_apply _⟩
    have ek:β.1 (β⁻¹.1 a)=a:=β.1.apply_symm_apply a
    exact aP (β⁻¹.1 a) (𝒬 _ hu) (by rwa [ek])
  have ct:G2.card≤ (Q.filter fun π=>π.1 x=k∧π.1 i=y).card:=by
    have hinj:𝔘 (fun β:Alt n=>σ*β⁻¹):=
      fun fw h0 h=>inv_injective (mul_left_cancel h)
    rw [←𝒴 G2 hinj]
    exact 𝒲 df
  have cr: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb (by omega)
  have eC:μ G1≤μ (Q.filter fun π=>π.1 x=i∧π.1 z=x):=aG dc
  have eD:μ G2≤μ (Q.filter fun π=>π.1 x=k∧π.1 i=y):=by
    unfold μ;exact div_le_div_of_nonneg_right (by exact_mod_cast ct) cr.le
  have eB:c_avoid/ ((n:ℝ)* ((n:ℝ)-1))≤
      μ (Q.filter fun π=>π.1 x=k∧π.1 i=y)+μ (Q.filter fun π=>π.1 x=i∧π.1 z=x):=
    dN.trans ((aG eb).trans ((b6 G1 G2).trans (by linarith)))
  refine ⟨a0, ?_⟩
  by_contra dS
  push Not at dS
  have dL: (0:ℝ)< (n:ℝ):=by positivity
  have d6: (0:ℝ)< (n:ℝ)-1:=by
    have : (100000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  have h5:0<c_avoid/ ((n:ℝ)* ((n:ℝ)-1)):=
    div_pos ak (mul_pos dL d6)
  have h6: (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))+ (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))=
      (2/3)* (c_avoid/ ((n:ℝ)* ((n:ℝ)-1))):=by ring
  linarith
private lemma iH {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (Idx:Finset ι) (Q:Finset α) (A:ι→Finset α) (ar:∀e∈Idx,A e⊆Q):
    (∑e∈Idx,((A e).card:ℝ))-
      (∑a0∈Idx,∑aa∈Idx.erase a0,((A a0∩A aa).card:ℝ))≤ (Q.card:ℝ):=by
  classical
  have h1:∑e∈Idx,((A e).card:ℝ)=∑π∈Q,((Idx.filter fun e=>π∈A e).card:ℝ):=by
    have ha:∀e∈Idx,((A e).card:ℝ)=∑π∈Q,if π∈A e then (1:ℝ) else 0:=by
      intro e he
      rw [←𝓅,𝓶,𝓿.mpr (ar e he),
        𝒩,nsmul_eq_mul,mul_one]
    rw [𝒰 rfl ha,𝓉]
    refine 𝒰 rfl fun π _=> ?_
    rw [←𝓅,𝒩,nsmul_eq_mul,mul_one]
  have h2:∑a0∈Idx,∑aa∈Idx.erase a0,((A a0∩A aa).card:ℝ)=
      ∑π∈Q,((Idx.filter fun e=>π∈A e).card:ℝ)* (((Idx.filter fun e=>π∈A e).card:ℝ)-1):=by
    have hb:∀a0∈Idx,∀aa∈Idx.erase a0,
        ((A a0∩A aa).card:ℝ)=∑π∈Q,if π∈A a0∧π∈A aa then (1:ℝ) else 0:=by
      intro a0 ab aa _
      have aP:A a0∩A aa⊆Q:=𝓐.trans (ar a0 ab)
      rw [←𝓅]
      have heq:Q.filter (fun π=>π∈A a0∧π∈A aa)=A a0∩A aa:=by
        ext π;simp only [𝒜,𝓦]
        exact ⟨fun h=>h.2,fun h=> ⟨aP (𝓦.mpr h),h⟩⟩
      rw [heq,𝒩,nsmul_eq_mul,mul_one]
    calc ∑a0∈Idx,∑aa∈Idx.erase a0,((A a0∩A aa).card:ℝ)
        =∑a0∈Idx,∑aa∈Idx.erase a0,∑π∈Q,if π∈A a0∧π∈A aa then (1:ℝ) else 0:=
          𝒰 rfl fun a0 ab=>𝒰 rfl fun aa aW=>hb a0 ab aa aW
      _=∑a0∈Idx,∑π∈Q,∑aa∈Idx.erase a0,if π∈A a0∧π∈A aa then (1:ℝ) else 0:=
          𝒰 rfl fun _ _=>𝓉
      _=∑π∈Q,∑a0∈Idx,∑aa∈Idx.erase a0,if π∈A a0∧π∈A aa then (1:ℝ) else 0:=
          𝓉
      _=∑π∈Q,((Idx.filter fun e=>π∈A e).card:ℝ)* (((Idx.filter fun e=>π∈A e).card:ℝ)-1):=by
          refine 𝒰 rfl fun π _=> ?_
          let R:=Idx.filter fun e=>π∈A e
          have aN:∀a0∈Idx,
              (∑aa∈Idx.erase a0,if π∈A a0∧π∈A aa then (1:ℝ) else 0)=
                if a0∈R then ((R.card:ℝ)-1) else 0:=by
            intro a0 ab
            by_cases af:π∈A a0
            · have an:a0∈R:=𝒜.mpr ⟨ab,af⟩
              simp only [an,↓reduceIte,af,true_and]
              rw [←𝓅,𝒩,nsmul_eq_mul,mul_one]
              have heq: (Idx.erase a0).filter (fun aa=>π∈A aa)=R.erase a0:=by
                ext aa;simp only [R,𝒜,𝓧];tauto
              rw [heq,𝔊 an,𝓃 (𝕟.mpr ⟨a0,an⟩)]
              simp
            · have aS:a0∉R:=fun h=>af (𝒜.mp h).2
              simp [aS,af]
          rw [𝒰 rfl aN,←𝓅,
            𝓶,𝓿.mpr (𝓁 _ _),
            𝒩,nsmul_eq_mul]
  rw [h1,h2,←𝔧]
  calc ∑π∈Q,(((Idx.filter fun e=>π∈A e).card:ℝ)-
        ((Idx.filter fun e=>π∈A e).card:ℝ)* (((Idx.filter fun e=>π∈A e).card:ℝ)-1))
      ≤∑_π∈Q,(1:ℝ):=𝒯 fun π _=>by
        rcases Nat.lt_trichotomy (Idx.filter fun e=>π∈A e).card 1 with h0 | h1 | h2
        · have : (Idx.filter fun e=>π∈A e).card=0:=by omega
          rw [this];norm_num
        · rw [h1];norm_num
        · have ba: (2:ℝ)≤ ((Idx.filter fun e=>π∈A e).card:ℝ):=by exact_mod_cast h2
          nlinarith
    _=(Q.card:ℝ):=by rw [𝒩,nsmul_eq_mul,mul_one]
set_option maxHeartbeats 1200000 in
private lemma iz {n:ℕ} (hn:100000≤n)
    (eD:400*a4/c_avoid≤𝒢 (n:ℝ))
    (S:Finset (Alt n)) (x:Fin n) (J:Finset (Fin n)) (dW:x∉J)
    (da:a2*𝒢 (n:ℝ)≤ (J.card:ℝ))
    (hh: (J.card:ℝ)≤a4*𝒢 (n:ℝ))
    (ea:∀y∉J,((S.filter fun π=>π.1 x=y).card:ℝ)/
      ((𝒞.filter fun π:Alt n=>π.1 x=y).card:ℝ)<a3)
    (ei:μ ((𝒞.filter fun π:Alt n=>π.1 x∈J∧∀a∈J,π.1 a∉J)\S)<
      (c_avoid^2*a2/20000)/𝒢 (n:ℝ)):
    let F:=𝒞.filter fun π:Alt n=>π.1 x∈J∧∀a∈J,π.1 a∉J
    let Q:=F\S
    let Y:=(𝒞\J).filter fun y=>
      (J.card:ℝ)^2/4≤
        (((J×ˢ J).filter fun p=>
          (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=p.2∧π.1 p.1=y)).card:ℝ)
    μ (S.filter fun σ=>σ.1 x∈Y)≤μ Q/4:=by
  classical
  intro F Q Y
  let H:=μ Q
  have ab: (0:ℝ)< (n:ℝ):=by positivity
  have bc:0<𝒢 (n:ℝ):=𝓗.mpr ab
  have d6:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 ab.le
  have af: (0:ℝ)< (n:ℝ)-1:=by
    have : (100000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  have aP: (0:ℝ)< (n:ℝ)-2:=by
    have : (100000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  have aN: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb (by omega)
  have d1: (0:ℝ)< (J.card:ℝ):=by
    have :0<a2*𝒢 (n:ℝ):=by unfold a2;positivity
    linarith
  have dc:∀L:Finset (Fin n),L⊆Y→ (L.card:ℝ)≤c_avoid* (n:ℝ)/ (200* (J.card:ℝ))→
      c_avoid* (L.card:ℝ)* (J.card:ℝ)^2/ (24* (n:ℝ)^2)≤H:=by
    intro L ar ej
    let Idx:=J×ˢ L
    let A (e:Fin n×Fin n):Finset (Alt n):=Q.filter fun π=>π.1 e.1=e.2
    have hF:∀e∈Idx,A e⊆Q:=fun e _=>𝓁 _ _
    have hB:=iH Idx Q A hF
    have ih: (∑e∈Idx,μ (A e))- (∑a0∈Idx,∑aa∈Idx.erase a0,μ (A a0∩A aa))≤H:=by
      have hdiv:=div_le_div_of_nonneg_right hB aN.le
      rw [sub_div,𝓢,𝓢] at hdiv
      have h0:∀a0∈Idx,(∑aa∈Idx.erase a0,((A a0∩A aa).card:ℝ))/ (𝒪 (Alt n):ℝ)=
          ∑aa∈Idx.erase a0,μ (A a0∩A aa):=fun a0 _=>by rw [𝓢];rfl
      rw [𝒰 rfl h0] at hdiv
      exact hdiv
    have fw:c_avoid* (L.card:ℝ)* (J.card:ℝ)^2/ (12* (n:ℝ)* ((n:ℝ)-1))≤∑e∈Idx,μ (A e):=by
      have h7:∀e∈Idx,μ (A e)=∑k∈J,μ (Q.filter fun π=>π.1 x=k∧π.1 e.1=e.2):=by
        intro e _
        have bS:A e=J.biUnion fun k=>Q.filter fun π=>π.1 x=k∧π.1 e.1=e.2:=by
          ext π;simp only [A,𝒜,𝒷]
          constructor
          · rintro ⟨an,cf⟩
            have bW:π.1 x∈J:=(𝒜.mp (𝒦.mp an).1).2.1
            exact ⟨π.1 x,bW,an,rfl,cf⟩
          · rintro ⟨k,_,an,_,cf⟩;exact ⟨an,cf⟩
        have hl:𝓊 (J:Set (Fin n)) (fun k=>Q.filter fun π=>π.1 x=k∧π.1 e.1=e.2):=by
          intro k₁ _ k₂ _ hS;dsimp only [𝓜];rw [𝒹]
          intro π h1 h2;exact hS ((𝒜.mp h1).2.1.symm.trans (𝒜.mp h2).2.1)
        rw [bS,bT hl]
      rw [𝒰 rfl h7,𝔉]
      have h6:∀y∈L,c_avoid* (J.card:ℝ)^2/ (12* (n:ℝ)* ((n:ℝ)-1))≤
          ∑i∈J,∑k∈J,μ (Q.filter fun π=>π.1 x=k∧π.1 i=y):=by
        intro y hV
        have hX:=(𝒜.mp (ar hV)).2
        let ca:=(J×ˢ J).filter fun p=>
          (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=p.2∧π.1 p.1=y)
        calc c_avoid* (J.card:ℝ)^2/ (12* (n:ℝ)* ((n:ℝ)-1))
            =((J.card:ℝ)^2/4)* ((c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))):=by
              have l4: (n:ℝ)≠0:=ab.ne'
              have l5: (n:ℝ)-1≠0:=af.ne'
              field_simp;ring
          _≤ (ca.card:ℝ)* ((c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))):=
              mul_le_mul_of_nonneg_right hX (div_nonneg (by linarith [ak]) (mul_pos ab af).le)
          _=∑_p∈ca,((c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))):=by rw [𝒩,nsmul_eq_mul]
          _≤∑p∈ca,μ (Q.filter fun π=>π.1 x=p.2∧π.1 p.1=y):=
              𝒯 fun p hp=> (𝒜.mp hp).2
          _≤∑p∈J×ˢ J,μ (Q.filter fun π=>π.1 x=p.2∧π.1 p.1=y):=
              𝓣 (𝓁 _ _) fun _ _ _=>bt _
          _=∑i∈J,∑k∈J,μ (Q.filter fun π=>π.1 x=k∧π.1 i=y):=𝔈 _ _ _
      calc c_avoid* (L.card:ℝ)* (J.card:ℝ)^2/ (12* (n:ℝ)* ((n:ℝ)-1))
          =∑_y∈L,c_avoid* (J.card:ℝ)^2/ (12* (n:ℝ)* ((n:ℝ)-1)):=by
            rw [𝒩,nsmul_eq_mul];ring
        _≤_:=𝒯 h6
    have eC:∑a0∈Idx,∑aa∈Idx.erase a0,μ (A a0∩A aa)≤
        (L.card:ℝ)^2* (J.card:ℝ)^3/ ((n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2)):=by
      have ho:∀a0∈Idx,∀aa∈Idx.erase a0,
          μ (A a0∩A aa)≤ (J.card:ℝ)/ ((n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2)):=by
        intro a0 aS aa aW
        have hC:aa≠a0:=(𝓧.mp aW).1
        have cr:aa∈Idx:=(𝓧.mp aW).2
        have hN:a0.1∈J:=(𝒱.mp aS).1
        have hT:a0.2∉J:=(𝒦.mp (𝒜.mp (ar (𝒱.mp aS).2)).1).2
        have hR:aa.1∈J:=(𝒱.mp cr).1
        have hU:aa.2∉J:=(𝒦.mp (𝒜.mp (ar (𝒱.mp cr).2)).1).2
        by_cases ba:a0.1=aa.1
        · have hu:a0.2≠aa.2:=fun h=>hC (Prod.ext ba.symm h.symm)
          have bP:A a0∩A aa= ∅ :=by
            ext π;simp only [A,𝓦,𝒜,𝒽,iff_false]
            rintro ⟨⟨_,h1⟩,⟨_,h2⟩⟩;exact hu (h1.symm.trans (ba▸h2))
          rw [bP];simp only [μ,𝓫,𝔏,zero_div]
          exact div_nonneg (𝒸 _) (mul_pos (mul_pos ab af) aP).le
        · by_cases df:a0.2=aa.2
          · have bP:A a0∩A aa= ∅ :=by
              ext π;simp only [A,𝓦,𝒜,𝒽,iff_false]
              rintro ⟨⟨_,h1⟩,⟨_,h2⟩⟩;exact ba (π.1.injective (h1.trans (df.trans h2.symm)))
            rw [bP];simp only [μ,𝓫,𝔏,zero_div]
            exact div_nonneg (𝒸 _) (mul_pos (mul_pos ab af) aP).le
          · have ht:A a0∩A aa⊆J.biUnion fun k=>
                𝒞.filter fun π:Alt n=>π.1 x=k∧π.1 a0.1=a0.2∧π.1 aa.1=aa.2:=by
              intro π hπ
              have ⟨h1,h2⟩:=𝓦.mp hπ
              have ⟨an,hπ1⟩:=𝒜.mp h1
              have ⟨_,hπ2⟩:=𝒜.mp h2
              have bW:π.1 x∈J:=(𝒜.mp (𝒦.mp an).1).2.1
              exact 𝒷.mpr ⟨π.1 x,bW,𝒜.mpr ⟨𝒥 _,rfl,hπ1,hπ2⟩⟩
            calc μ (A a0∩A aa)
                ≤∑k∈J,μ (𝒞.filter fun π:Alt n=>π.1 x=k∧π.1 a0.1=a0.2∧π.1 aa.1=aa.2):=
                  (aG ht).trans (b5 _ _)
              _=∑_k∈J,(1/ ((n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2))):=
                  𝒰 rfl fun k hk=>
                    kt (by omega) (fun h=>dW (h▸hN)) (fun h=>dW (h▸hR)) ba
                      (fun h=>hT (h▸hk)) (fun h=>hU (h▸hk)) df
              _=(J.card:ℝ)/ ((n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2)):=by
                  rw [𝒩,nsmul_eq_mul];ring
      calc ∑a0∈Idx,∑aa∈Idx.erase a0,μ (A a0∩A aa)
          ≤∑a0∈Idx,∑_e₂∈Idx.erase a0,((J.card:ℝ)/ ((n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2))):=
            𝒯 fun a0 aS=>𝒯 fun aa aW=>ho a0 aS aa aW
        _≤∑_e₁∈Idx,∑_e₂∈Idx,((J.card:ℝ)/ ((n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2))):=
            𝒯 fun a0 _=>𝓣 (𝕦 _ _) fun _ _ _=>
              div_nonneg (𝒸 _) (mul_pos (mul_pos ab af) aP).le
        _=(L.card:ℝ)^2* (J.card:ℝ)^3/ ((n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2)):=by
            rw [𝒩,𝒩,nsmul_eq_mul,nsmul_eq_mul]
            simp only [Idx,𝓘];push_cast;ring
    have hZ:c_avoid* (L.card:ℝ)* (J.card:ℝ)^2/ (12* (n:ℝ)^2)≤∑e∈Idx,μ (A e):=by
      refine le_trans ?_ fw
      apply div_le_div_of_nonneg_left (by have :=ak;positivity) (by nlinarith)
      nlinarith
    have hY:∑a0∈Idx,∑aa∈Idx.erase a0,μ (A a0∩A aa)≤
        c_avoid* (L.card:ℝ)* (J.card:ℝ)^2/ (24* (n:ℝ)^2):=by
      refine eC.trans ?_
      have eA: (n:ℝ)^3/2≤ (n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2):=by
        have kX: (100000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
        nlinarith
      have es:0< (n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2):=mul_pos (mul_pos ab af) aP
      have hJ: (L.card:ℝ)* (J.card:ℝ)≤c_avoid* (n:ℝ)/200:=by
        have :=(le_div_iff₀ (by positivity :0<200* (J.card:ℝ))).mp ej
        linarith
      rw [div_le_div_iff₀ es (by positivity :0<24* (n:ℝ)^2)]
      have h1: (L.card:ℝ)^2* (J.card:ℝ)^3* (24* (n:ℝ)^2)≤
          (c_avoid* (n:ℝ)/200)* ((L.card:ℝ)* (J.card:ℝ)^2* (24* (n:ℝ)^2)):=by
        have heq: (L.card:ℝ)^2* (J.card:ℝ)^3* (24* (n:ℝ)^2)=
            ((L.card:ℝ)* (J.card:ℝ))* ((L.card:ℝ)* (J.card:ℝ)^2* (24* (n:ℝ)^2)):=by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hJ (by positivity)
      have h2: (c_avoid* (n:ℝ)/200)* ((L.card:ℝ)* (J.card:ℝ)^2* (24* (n:ℝ)^2))≤
          c_avoid* (L.card:ℝ)* (J.card:ℝ)^2* ((n:ℝ)^3/2):=by
        have l8:0≤c_avoid* (L.card:ℝ)* (J.card:ℝ)^2* (n:ℝ)^3:=by
          have :=ak;positivity
        have l0: (c_avoid* (n:ℝ)/200)* ((L.card:ℝ)* (J.card:ℝ)^2* (24* (n:ℝ)^2))=
            (24/200:ℝ)* (c_avoid* (L.card:ℝ)* (J.card:ℝ)^2* (n:ℝ)^3):=by ring
        have l1:c_avoid* (L.card:ℝ)* (J.card:ℝ)^2* ((n:ℝ)^3/2)=
            (1/2:ℝ)* (c_avoid* (L.card:ℝ)* (J.card:ℝ)^2* (n:ℝ)^3):=by ring
        linarith
      have h3:c_avoid* (L.card:ℝ)* (J.card:ℝ)^2* ((n:ℝ)^3/2)≤
          c_avoid* (L.card:ℝ)* (J.card:ℝ)^2* ((n:ℝ)* ((n:ℝ)-1)* ((n:ℝ)-2)):=
        mul_le_mul_of_nonneg_left eA (by have :=ak;positivity)
      linarith
    have ka:c_avoid* (L.card:ℝ)* (J.card:ℝ)^2/ (24* (n:ℝ)^2)=
        c_avoid* (L.card:ℝ)* (J.card:ℝ)^2/ (12* (n:ℝ)^2)-
        c_avoid* (L.card:ℝ)* (J.card:ℝ)^2/ (24* (n:ℝ)^2):=by ring
    linarith
  have ek: (Y.card:ℝ)≤c_avoid* (n:ℝ)/ (200* (J.card:ℝ)):=by
    by_contra dS;push Not at dS
    let ℓ:=Nat.floor (c_avoid* (n:ℝ)/ (200* (J.card:ℝ)))
    have hℓ_le_R: (ℓ:ℝ)≤c_avoid* (n:ℝ)/ (200* (J.card:ℝ)):=
      Nat.floor_le (div_nonneg (mul_nonneg ak.le ab.le) (by positivity))
    have hℓ_le_Y:ℓ≤Y.card:=by
      have : (ℓ:ℝ)< (Y.card:ℝ):=lt_of_le_of_lt hℓ_le_R dS
      exact_mod_cast this.le
    obtain ⟨L,ar,ct⟩:=𝔞 hℓ_le_Y
    have dN:=dc L ar (by rwa [ct])
    rw [ct] at dN
    have hℓ_ge:c_avoid* (n:ℝ)/ (400* (J.card:ℝ))≤ (ℓ:ℝ):=by
      have h1:c_avoid* (n:ℝ)/ (200* (J.card:ℝ))-1< (ℓ:ℝ):=
        Nat.sub_one_lt_floor (c_avoid* (n:ℝ)/ (200* (J.card:ℝ)))
      have h2: (2:ℝ)≤c_avoid* (n:ℝ)/ (200* (J.card:ℝ)):=by
        rw [le_div_iff₀ (by positivity :0<200* (J.card:ℝ))]
        have h3:=(div_le_iff₀ ak).mp eD
        have h4:=mul_le_mul_of_nonneg_right h3 bc.le
        have h5:400* (J.card:ℝ)≤400* (a4*𝒢 (n:ℝ)):=
          mul_le_mul_of_nonneg_left hh (by norm_num)
        nlinarith [d6]
      have kc:c_avoid* (n:ℝ)/ (400* (J.card:ℝ))=
          (c_avoid* (n:ℝ)/ (200* (J.card:ℝ)))/2:=by ring
      linarith
    have ec: (c_avoid^2*a2/20000)/𝒢 (n:ℝ)≤H:=by
      refine le_trans ?_ dN
      have h1:c_avoid* (c_avoid* (n:ℝ)/ (400* (J.card:ℝ)))* (J.card:ℝ)^2/ (24* (n:ℝ)^2)≤
          c_avoid* (ℓ:ℝ)* (J.card:ℝ)^2/ (24* (n:ℝ)^2):=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_ge ak.le) (sq_nonneg _)
      refine le_trans ?_ h1
      have hr:c_avoid* (c_avoid* (n:ℝ)/ (400* (J.card:ℝ)))* (J.card:ℝ)^2/ (24* (n:ℝ)^2)=
          c_avoid^2* (J.card:ℝ)/ (9600* (n:ℝ)):=by
        have l3:=d1.ne'
        have l6:=ab.ne'
        field_simp;ring
      rw [hr,div_le_div_iff₀ bc (by positivity :0<9600* (n:ℝ))]
      have hmul:=mul_le_mul_of_nonneg_left da (sq_nonneg c_avoid)
      have kW:=mul_le_mul_of_nonneg_right hmul bc.le
      have kZ:0≤c_avoid^2*a2* (n:ℝ):=by unfold a2;positivity
      have l2:c_avoid^2*a2/20000* (9600* (n:ℝ))=
          (9600/20000:ℝ)* (c_avoid^2*a2* (n:ℝ)):=by ring
      have l7:c_avoid^2* (a2*𝒢 (n:ℝ))*𝒢 (n:ℝ)=
          c_avoid^2*a2* (n:ℝ):=by
        calc c_avoid^2* (a2*𝒢 (n:ℝ))*𝒢 (n:ℝ)
            =c_avoid^2*a2* (𝒢 (n:ℝ)*𝒢 (n:ℝ)):=by ring
          _=c_avoid^2*a2* (n:ℝ):=by rw [d6]
      linarith
    exact not_lt_of_ge ec ei
  have ey:=dc Y (Finset.Subset.refl Y) ek
  have eb: (Y.card:ℝ)≤24*H* (n:ℝ)^2/ (c_avoid* (J.card:ℝ)^2):=by
    have hE:0<c_avoid* (J.card:ℝ)^2:=mul_pos ak (sq_pos_of_pos d1)
    rw [le_div_iff₀ hE]
    have h1:=(div_le_iff₀ (by positivity :0<24* (n:ℝ)^2)).mp ey
    linarith
  have hz:μ (S.filter fun σ=>σ.1 x∈Y)≤ (a3/ (n:ℝ))* (Y.card:ℝ):=by
    have bS:S.filter (fun σ=>σ.1 x∈Y)=Y.biUnion fun y=>S.filter fun σ=>σ.1 x=y:=by
      ext σ;simp only [𝒜,𝒷]
      exact ⟨fun ⟨h1,h2⟩=> ⟨σ.1 x,h2,h1,rfl⟩,fun ⟨y,hy,h1,h2⟩=> ⟨h1,h2▸hy⟩⟩
    rw [bS]
    calc μ (Y.biUnion fun y=>S.filter fun σ=>σ.1 x=y)
        ≤∑y∈Y,μ (S.filter fun σ=>σ.1 x=y):=b5 _ _
      _≤∑_y∈Y,(a3/ (n:ℝ)):=𝒯 fun y hy=>by
          have hH:y∉J:=(𝒦.mp (𝒜.mp hy).1).2
          have hd:=ea y hH
          have dL:=bk (by omega) x y
          unfold μ at dL⊢
          have h8: ((𝒞.filter fun π:Alt n=>π.1 x=y).card:ℝ)=
              (𝒪 (Alt n):ℝ)/ (n:ℝ):=by
            have :=(div_eq_iff aN.ne').mp dL
            linarith [show (1/ (n:ℝ))* (𝒪 (Alt n):ℝ)=(𝒪 (Alt n):ℝ)/ (n:ℝ) by ring]
          rw [h8] at hd
          have eB:0< (𝒪 (Alt n):ℝ)/ (n:ℝ):=div_pos aN ab
          have h1:=(div_lt_iff₀ eB).mp hd
          rw [div_le_div_iff₀ aN ab]
          have h2:a3* ((𝒪 (Alt n):ℝ)/ (n:ℝ))* (n:ℝ)=
              a3* (𝒪 (Alt n):ℝ):=by field_simp
          nlinarith
      _=(a3/ (n:ℝ))* (Y.card:ℝ):=by rw [𝒩,nsmul_eq_mul];ring
  refine hz.trans ?_
  have h1: (a3/ (n:ℝ))* (Y.card:ℝ)≤ (a3/ (n:ℝ))* (24*H* (n:ℝ)^2/ (c_avoid* (J.card:ℝ)^2)):=
    mul_le_mul_of_nonneg_left eb (div_nonneg aL.le ab.le)
  have hv:a2^2* (n:ℝ)≤ (J.card:ℝ)^2:=by
    have hK:0≤a2*𝒢 (n:ℝ):=by unfold a2;positivity
    have dP:=pow_le_pow_left₀ hK da 2
    rw [mul_pow,𝓾 ab.le] at dP
    exact dP
  have h2: (a3/ (n:ℝ))* (24*H* (n:ℝ)^2/ (c_avoid* (J.card:ℝ)^2))≤
      (24*a3/ (c_avoid*a2^2))*H:=by
    have h9:0≤H:=bt _
    have hM:0<c_avoid* (a2^2* (n:ℝ)):=by
      unfold a2;exact mul_pos ak (mul_pos (by norm_num) ab)
    have hle:24*H* (n:ℝ)^2/ (c_avoid* (J.card:ℝ)^2)≤
        24*H* (n:ℝ)^2/ (c_avoid* (a2^2* (n:ℝ))):=
      div_le_div_of_nonneg_left (by positivity) hM (mul_le_mul_of_nonneg_left hv ak.le)
    have hmul:=mul_le_mul_of_nonneg_left hle (div_nonneg aL.le ab.le)
    have heq: (a3/ (n:ℝ))* (24*H* (n:ℝ)^2/ (c_avoid* (a2^2* (n:ℝ))))=
        (24*a3/ (c_avoid*a2^2))*H:=by
      have hA:=ak.ne'
      have kY:a2≠0:=by unfold a2;norm_num
      field_simp
    linarith
  have iv:24*a3/ (c_avoid*a2^2)≤1/4:=by
    unfold a3 a2
    have hA:=ak.ne'
    have :24* (c_avoid/1000000)/ (c_avoid* (1/100:ℝ)^2)=24/100:=by field_simp;ring
    linarith
  have h9:0≤H:=bt _
  nlinarith
set_option maxHeartbeats 800000 in
private lemma gs {n:ℕ} (hn:100000≤n)
    (S:Finset (Alt n)) (dL:ProdFree (S:Set (Alt n)))
    (x:Fin n) (J:Finset (Fin n)) (dN:x∉J)
    (cf:a2*𝒢 (n:ℝ)≤ (J.card:ℝ))
    (aP: (J.card:ℝ)≤a4*𝒢 (n:ℝ))
    (ej:μ ((𝒞.filter fun π:Alt n=>π.1 x∈J∧∀a∈J,π.1 a∉J)\S)≤
      (c_avoid*a2/200)/𝒢 (n:ℝ))
    (dW: (1/2:ℝ)^J.card≤ (c_avoid*a2^2)/ (48* (n:ℝ))):
    let F:=𝒞.filter fun π:Alt n=>π.1 x∈J∧∀a∈J,π.1 a∉J
    let Q:=F\S
    let Y:=(𝒞\J).filter fun y=>
      (J.card:ℝ)^2/4≤
        (((J×ˢ J).filter fun p=>
          (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=p.2∧π.1 p.1=y)).card:ℝ)
    μ (S.filter fun σ=>σ.1 x∉J∧σ.1 x∉Y)≤μ Q/4:=by
  classical
  intro F Q Y
  let H:=μ Q
  have aa: (0:ℝ)< (n:ℝ):=by positivity
  have eC:0<𝒢 (n:ℝ):=𝓗.mpr aa
  have hV:𝒢 (n:ℝ)*𝒢 (n:ℝ)=(n:ℝ):=𝓂 aa.le
  have aW: (0:ℝ)< (n:ℝ)-1:=by
    have : (100000:ℝ)≤ (n:ℝ):=by exact_mod_cast hn
    linarith
  have ba: (0:ℝ)< (J.card:ℝ):=by
    have :0<a2*𝒢 (n:ℝ):=by unfold a2;positivity
    linarith
  let ab (i z:Fin n):Prop:=
    (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=i∧π.1 z=x)
  let Z0:Finset (Fin n):=(𝒞.erase x).filter fun z=>
    (J.card:ℝ)/2≤ ((J.filter fun i=>ab i z).card:ℝ)
  have bW: (Z0.card:ℝ)≤6*H* (n:ℝ)* ((n:ℝ)-1)/ (c_avoid* (J.card:ℝ)):=by
    let af:=(J×ˢ Z0).filter fun p=>ab p.1 p.2
    have h6:𝓊 (af:Set (Fin n×Fin n))
        (fun p=>Q.filter fun π=>π.1 x=p.1∧π.1 p.2=x):=by
      intro p₁ _ p₂ _ hH;dsimp only [𝓜];rw [𝒹]
      intro π h1 h2
      have ⟨_,h1x,h1z⟩:=𝒜.mp h1
      have ⟨_,h2x,h2z⟩:=𝒜.mp h2
      exact hH (Prod.ext (h1x.symm.trans h2x) (π.1.injective (h1z.trans h2z.symm)))
    have bS:af.biUnion (fun p=>Q.filter fun π=>π.1 x=p.1∧π.1 p.2=x)⊆Q:=by
      intro π hπ;obtain ⟨_,_,h2⟩:=𝒷.mp hπ;exact (𝒜.mp h2).1
    have eD:∑p∈af,μ (Q.filter fun π=>π.1 x=p.1∧π.1 p.2=x)≤H:=by
      rw [←bT h6];exact aG bS
    have dS: (Z0.card:ℝ)* ((J.card:ℝ)/2)≤ (af.card:ℝ):=by
      have aS:af.card=∑z∈Z0,(J.filter fun i=>ab i z).card:=by
        rw [𝓻,𝓅,𝔉]
        refine 𝒰 rfl fun z _=> ?_
        rw [𝓻,𝓅]
      rw [aS,𝓭]
      calc (Z0.card:ℝ)* ((J.card:ℝ)/2)
          =∑_z∈Z0,((J.card:ℝ)/2):=by rw [𝒩,nsmul_eq_mul]
        _≤∑z∈Z0,((J.filter fun i=>ab i z).card:ℝ):=
            𝒯 fun z hz=> (𝒜.mp hz).2
    have hr: (af.card:ℝ)* ((c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1)))≤H:=by
      calc (af.card:ℝ)* ((c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1)))
          =∑_p∈af,((c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))):=by rw [𝒩,nsmul_eq_mul]
        _≤∑p∈af,μ (Q.filter fun π=>π.1 x=p.1∧π.1 p.2=x):=
            𝒯 fun p hp=> (𝒜.mp hp).2
        _≤H:=eD
    have h1: (Z0.card:ℝ)* ((J.card:ℝ)/2)* ((c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1)))≤H:=
      (mul_le_mul_of_nonneg_right dS (div_nonneg (by linarith [ak]) (mul_pos aa aW).le)).trans hr
    have ek:0<c_avoid* (J.card:ℝ):=mul_pos ak ba
    rw [le_div_iff₀ ek]
    have h2:=mul_le_mul_of_nonneg_right h1 (show (0:ℝ)≤6* (n:ℝ)* ((n:ℝ)-1) by nlinarith)
    have kX: (Z0.card:ℝ)* ((J.card:ℝ)/2)* ((c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1)))*
        (6* (n:ℝ)* ((n:ℝ)-1))=(Z0.card:ℝ)* (c_avoid* (J.card:ℝ)):=by
      have kY: (n:ℝ)≠0:=aa.ne'
      have kZ: (n:ℝ)-1≠0:=aW.ne'
      field_simp;ring
    linarith
  let s:ℕ:=(J.card+1)/2
  have d1:∀σ∈S.filter (fun σ=>σ.1 x∉J∧σ.1 x∉Y),
      s≤ (J.filter fun k=>σ⁻¹.1 k∈Z0).card:=by
    intro σ hσ
    have ⟨hσS,hynJ,hynY⟩:=𝒜.mp hσ
    let y:=σ.1 x
    have hX: (((J×ˢ J).filter fun p=>
        (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=p.2∧π.1 p.1=y)).card:ℝ)<
        (J.card:ℝ)^2/4:=by
      by_contra da;push Not at da
      exact hynY (𝒜.mpr ⟨𝒦.mpr ⟨𝒥 _,hynJ⟩,da⟩)
    let an:=(J×ˢ J).filter fun p=>ab p.1 (σ⁻¹.1 p.2)
    have hY: (3/4:ℝ)* (J.card:ℝ)^2< (an.card:ℝ):=by
      have bc:J×ˢ J⊆ ((J×ˢ J).filter fun p=>
          (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=p.2∧π.1 p.1=y))∪an:=by
        intro p hp
        have ⟨hi,hk⟩:=𝒱.mp hp
        rcases (eF hn S dL x J dN aP σ hσS hynJ p.1 p.2 hi hk).2 with hA | hB
        · exact 𝒵 _ (𝒜.mpr ⟨hp,hA⟩)
        · exact 𝒬 _ (𝒜.mpr ⟨hp,hB⟩)
      have ka: (J.card:ℝ)^2≤
          (((J×ˢ J).filter fun p=>
            (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=p.2∧π.1 p.1=y)).card:ℝ)+
          (an.card:ℝ):=by
        have h1:=(𝒲 bc).trans (𝓓 _ _)
        rw [𝓘] at h1
        have hv: ((J.card*J.card:ℕ):ℝ)≤
            ((((J×ˢ J).filter fun p=>
              (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ (Q.filter fun π=>π.1 x=p.2∧π.1 p.1=y)).card+
              an.card:ℕ):ℝ):=by exact_mod_cast h1
        push_cast at hv;nlinarith
      linarith
    let a0:=J.filter fun k=>σ⁻¹.1 k∈Z0
    have hZ: (an.card:ℝ)≤ (a0.card:ℝ)* (J.card:ℝ)+ ((J.card:ℝ)- (a0.card:ℝ))* ((J.card:ℝ)/2):=by
      have hsum: (an.card:ℝ)=∑k∈J,((J.filter fun i=>ab i (σ⁻¹.1 k)).card:ℝ):=by
        have h1:an.card=∑k∈J,(J.filter fun i=>ab i (σ⁻¹.1 k)).card:=by
          rw [𝓻,𝓅,𝔉]
          refine 𝒰 rfl fun k _=> ?_
          rw [𝓻,𝓅]
        rw [h1,𝓭]
      rw [hsum]
      have h9:∀k∈J,((J.filter fun i=>ab i (σ⁻¹.1 k)).card:ℝ)≤
          if k∈a0 then (J.card:ℝ) else (J.card:ℝ)/2:=by
        intro k hk
        by_cases bP:k∈a0
        · simp only [bP,↓reduceIte]
          exact_mod_cast 𝕲 _ _
        · simp only [bP,↓reduceIte]
          have hM:σ⁻¹.1 k≠x:=(eF hn S dL x J dN aP σ hσS hynJ k k hk hk).1
          by_contra dc;push Not at dc
          exact bP (𝒜.mpr ⟨hk,𝒜.mpr ⟨𝓧.mpr ⟨hM,𝒥 _⟩,dc.le⟩⟩)
      calc ∑k∈J,((J.filter fun i=>ab i (σ⁻¹.1 k)).card:ℝ)
          ≤∑k∈J,if k∈a0 then (J.card:ℝ) else (J.card:ℝ)/2:=𝒯 h9
        _=(a0.card:ℝ)* (J.card:ℝ)+ ((J\a0).card:ℝ)* ((J.card:ℝ)/2):=by
            rw [𝕔,𝒩,𝒩,nsmul_eq_mul,nsmul_eq_mul]
            have h1:J.filter (fun k=>k∈a0)=a0:=by
              rw [𝓶,𝓿.mpr (𝓁 _ _)]
            have h2:J.filter (fun k=>k∉a0)=J\a0:=by
              ext k;simp only [𝒜,𝒦]
            rw [h1,h2]
        _=(a0.card:ℝ)* (J.card:ℝ)+ ((J.card:ℝ)- (a0.card:ℝ))* ((J.card:ℝ)/2):=by
            rw [𝓍,𝕤.mpr (𝓁 _ _),
              𝓃 (𝒲 (𝓁 _ _))]
    have iv: (J.card:ℝ)/2< (a0.card:ℝ):=by nlinarith
    have hS:J.card<2*a0.card:=by
      have : (J.card:ℝ)< (2*a0.card:ℕ):=by push_cast;linarith
      exact_mod_cast this
    change s≤a0.card
    dsimp only [s]
    omega
  by_cases ct:Z0.card<s
  · have fw:S.filter (fun σ=>σ.1 x∉J∧σ.1 x∉Y)= ∅ :=by
      ext σ;simp only [𝒽,iff_false]
      intro hσ
      have kc:=d1 σ hσ
      have bS: (J.filter fun k=>σ⁻¹.1 k∈Z0).image σ⁻¹.1⊆Z0:=by
        intro z hz;obtain ⟨k,hk,rfl⟩:=𝒳.mp hz;exact (𝒜.mp hk).2
      have hle:=𝒲 bS
      rw [𝒴 _ σ⁻¹.1.injective] at hle
      omega
    rw [fw];simp only [μ,𝓫,𝔏,zero_div]
    exact div_nonneg (bt _) (by norm_num)
  · push Not at ct
    have hN:c_avoid*a2^2/ (12* (n:ℝ))≤H:=by
      have h8: (J.card:ℝ)/2≤ (Z0.card:ℝ):=by
        have ht:J.card≤2*s:=by dsimp only [s];omega
        have h1: (J.card:ℝ)≤2* (s:ℝ):=by exact_mod_cast ht
        have h2: (s:ℝ)≤ (Z0.card:ℝ):=by exact_mod_cast ct
        linarith
      have h1:=h8.trans bW
      have h2:=(le_div_iff₀ (mul_pos ak ba)).mp h1
      have hh:a2^2* (n:ℝ)≤ (J.card:ℝ)^2:=by
        have hF:0≤a2*𝒢 (n:ℝ):=by unfold a2;positivity
        have d6:=pow_le_pow_left₀ hF cf 2
        rw [mul_pow,𝓾 aa.le] at d6
        exact d6
      have h3:c_avoid*a2^2* (n:ℝ)≤12*H* (n:ℝ)* ((n:ℝ)-1):=by
        have hmul:=mul_le_mul_of_nonneg_left hh ak.le
        nlinarith
      rw [div_le_iff₀ (by positivity :0<12* (n:ℝ))]
      have ih:0≤H:=bt _
      nlinarith
    have ea: (Z0.card:ℝ)≤ (n:ℝ)/32:=by
      refine bW.trans ?_
      have h1:6*H* (n:ℝ)* ((n:ℝ)-1)≤6* ((c_avoid*a2/200)/𝒢 (n:ℝ))* (n:ℝ)^2:=by
        have hE:H≤ (c_avoid*a2/200)/𝒢 (n:ℝ):=ej
        have df:0≤ (c_avoid*a2/200)/𝒢 (n:ℝ):=by unfold a2;have :=ak;positivity
        have h4:H* (n:ℝ)≤ ((c_avoid*a2/200)/𝒢 (n:ℝ))* (n:ℝ):=
          mul_le_mul_of_nonneg_right hE aa.le
        have hT:H* (n:ℝ)* ((n:ℝ)-1)≤ ((c_avoid*a2/200)/𝒢 (n:ℝ))* (n:ℝ)* (n:ℝ):=
          mul_le_mul h4 (by linarith) aW.le (mul_nonneg df aa.le)
        nlinarith
      rw [div_le_div_iff₀ (mul_pos ak ba) (by norm_num : (0:ℝ)<32)]
      have h2:6* ((c_avoid*a2/200)/𝒢 (n:ℝ))* (n:ℝ)^2*32≤
          (n:ℝ)* (c_avoid* (a2*𝒢 (n:ℝ))):=by
        have heq:6* ((c_avoid*a2/200)/𝒢 (n:ℝ))* (n:ℝ)^2*32=
            (192/200:ℝ)* ((n:ℝ)* (c_avoid* (a2*𝒢 (n:ℝ)))):=by
          have kW:=eC.ne'
          field_simp;rw [𝓾 aa.le];ring
        have df:0≤ (n:ℝ)* (c_avoid* (a2*𝒢 (n:ℝ))):=by
          unfold a2;have :=ak;positivity
        linarith
      have h3: (n:ℝ)* (c_avoid* (a2*𝒢 (n:ℝ)))≤ (n:ℝ)* (c_avoid* (J.card:ℝ)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cf ak.le) aa.le
      linarith
    have bc:S.filter (fun σ=>σ.1 x∉J∧σ.1 x∉Y)⊆
        (J.powersetCard s).biUnion fun K=>𝒞.filter fun σ:Alt n=>∀k∈K,σ⁻¹.1 k∈Z0:=by
      intro σ hσ
      obtain ⟨K,cr,aN⟩:=𝔞 (d1 σ hσ)
      exact 𝒷.mpr ⟨K,𝓔.mpr ⟨cr.trans (𝓁 _ _),aN⟩,
        𝒜.mpr ⟨𝒥 _,fun k hk=> (𝒜.mp (cr hk)).2⟩⟩
    have ar:s+2≤n∧ (s:ℝ)≤ (n:ℝ)/2:=by
      have hU: (300:ℝ)≤𝒢 (n:ℝ):=by
        have : (90000:ℝ)≤ (n:ℝ):=by exact_mod_cast (show 90000≤n by omega)
        calc (300:ℝ)=𝒢 (90000:ℝ):=by
              rw [show (90000:ℝ)=300^2 by norm_num,𝓸 (by norm_num)]
          _≤𝒢 (n:ℝ):=𝓬 this
      have hJ:s≤J.card:=by dsimp only [s];omega
      have h1: (s:ℝ)≤8*𝒢 (n:ℝ):=le_trans (𝕆.mpr hJ) (by unfold a4 at aP;exact aP)
      have h2: (s:ℝ)+2≤ (n:ℝ)/2:=by nlinarith
      exact ⟨by exact_mod_cast (show (s:ℝ)+2≤ (n:ℝ) by linarith),by linarith⟩
    have h0:∀K∈J.powersetCard s,
        μ (𝒞.filter fun σ:Alt n=>∀k∈K,σ⁻¹.1 k∈Z0)≤ (1/16:ℝ)^s:=by
      intro K hK
      have aN:K.card=s:=(𝓔.mp hK).2
      have aS: (𝒞.filter fun σ:Alt n=>∀k∈K,σ⁻¹.1 k∈Z0).card=
          (𝒞.filter fun τ:Alt n=> (∀u∈ (∅ :Finset (Fin n)),τ.1 u=u)∧
            ∀k∈K,τ.1 k∉𝒞\Z0).card:=by
        refine 𝓳 (fun σ _=>σ⁻¹) (fun σ hσ=> ?_) (fun _ _ _ _ h=>inv_injective h) (fun τ dP=> ?_)
        · simp only [𝒜,𝒥,true_and,𝒽,IsEmpty.forall_iff,
            𝒦,not_not] at hσ⊢
          exact ⟨fun _=>trivial,fun k hk=>hσ k hk⟩
        · refine ⟨τ⁻¹, ?_,inv_inv τ⟩
          simp only [𝒜,𝒥,true_and,𝒽,IsEmpty.forall_iff,
            𝒦,not_not] at dP⊢
          intro k hk;simpa using dP.2 k hk
      have ca:=c6 (∅ :Finset (Fin n)) K (𝒞\Z0)
        (𝕪 K) (by simp [aN];omega) id (by simp)
      have ei: (𝒞\ ((∅ :Finset (Fin n)).image id∪ (𝒞\Z0))).card=Z0.card:=by
        have :𝒞\ ((∅ :Finset (Fin n)).image id∪ (𝒞\Z0))=Z0:=by
          ext z;simp
        rw [this]
      rw [ei,𝓫,𝕂,aN] at ca
      have eb:=c5 (n:=n) (by omega)
      have h5:μ (𝒞.filter fun σ:Alt n=>∀k∈K,σ⁻¹.1 k∈Z0)=
          ((Z0.card.descFactorial s:ℕ):ℝ)/ ((n.descFactorial s:ℕ):ℝ):=by
        unfold μ
        rw [aS]
        have ho:n.factorial=n.descFactorial s* (n-s).factorial:=by
          rw [mul_comm,𝓯 (by omega)]
        have h1: (2:ℝ)* ((𝒞.filter fun τ:Alt n=> (∀u∈ (∅ :Finset (Fin n)),τ.1 u=u)∧
            ∀k∈K,τ.1 k∉𝒞\Z0).card:ℝ)=
            ((Z0.card.descFactorial s:ℕ):ℝ)* (((n-s).factorial:ℕ):ℝ):=by
          exact_mod_cast ca
        have h2: (2:ℝ)* (𝒪 (Alt n):ℝ)=
            ((n.descFactorial s:ℕ):ℝ)* (((n-s).factorial:ℕ):ℝ):=by
          exact_mod_cast eb.trans ho
        have es: (0:ℝ)< (𝒪 (Alt n):ℝ):=by exact_mod_cast bb (by omega)
        have eB: (0:ℝ)< ((n.descFactorial s:ℕ):ℝ):=by
          exact_mod_cast 𝓪.mpr (by omega)
        have hR: (0:ℝ)< (((n-s).factorial:ℕ):ℝ):=by exact_mod_cast 𝓇 _
        rw [div_eq_div_iff es.ne' eB.ne']
        nlinarith
      rw [h5]
      have ec: ((Z0.card.descFactorial s:ℕ):ℝ)/ ((n.descFactorial s:ℕ):ℝ)≤
          ((Z0.card:ℝ)/ ((n:ℝ)- (s:ℝ)))^s:=by
        rw [𝓰,𝓰,𝕀,𝕀,
          ←𝕜]
        calc ∏i∈𝔛 s,(((Z0.card-i:ℕ):ℝ)/ ((n-i:ℕ):ℝ))
            ≤∏_i∈𝔛 s,((Z0.card:ℝ)/ ((n:ℝ)- (s:ℝ))):=
              𝕛 (fun i _=>by positivity) fun i hi=>by
                have h7:i<s:=𝕠.mp hi
                have hu: ((Z0.card-i:ℕ):ℝ)≤ (Z0.card:ℝ):=by exact_mod_cast 𝔰 Z0.card i
                have hl: (n:ℝ)- (s:ℝ)≤ ((n-i:ℕ):ℝ):=by
                  rw [𝓃 (by omega)]
                  have : (i:ℝ)≤ (s:ℝ):=by exact_mod_cast h7.le
                  linarith
                have eA:0< (n:ℝ)- (s:ℝ):=by linarith [ar.2]
                exact (div_le_div_of_nonneg_right hu (by exact_mod_cast (show 0≤n-i by omega))).trans
                  (div_le_div_of_nonneg_left (𝒸 _) eA hl)
          _=((Z0.card:ℝ)/ ((n:ℝ)- (s:ℝ)))^s:=by rw [𝕝,𝕰]
      refine ec.trans (pow_le_pow_left₀ (div_nonneg (𝒸 _) (by linarith [ar.2])) ?_ s)
      rw [div_le_iff₀ (by linarith [ar.2])]
      linarith [ea,ar.2]
    have ey: ((J.powersetCard s).card:ℝ)≤ (2:ℝ)^J.card:=by
      have h1: (J.powersetCard s).card≤J.powerset.card:=
        𝒲 fun K hK=>𝕡.mpr (𝓔.mp hK).1
      rw [𝕱] at h1
      exact_mod_cast h1
    calc μ (S.filter fun σ=>σ.1 x∉J∧σ.1 x∉Y)
        ≤∑K∈J.powersetCard s,μ (𝒞.filter fun σ:Alt n=>∀k∈K,σ⁻¹.1 k∈Z0):=
          (aG bc).trans (b5 _ _)
      _≤∑_K∈J.powersetCard s,(1/16:ℝ)^s:=𝒯 h0
      _=((J.powersetCard s).card:ℝ)* (1/16:ℝ)^s:=by rw [𝒩,nsmul_eq_mul]
      _≤ (2:ℝ)^J.card* (1/16:ℝ)^s:=mul_le_mul_of_nonneg_right ey (by positivity)
      _≤ (1/2:ℝ)^J.card:=by
          have hC:J.card≤2*s:=by dsimp only [s];omega
          have h1: (1/16:ℝ)^s=(1/4:ℝ)^ (2*s):=by
            rw [pow_mul];norm_num
          have h2: (1/4:ℝ)^ (2*s)≤ (1/4:ℝ)^J.card:=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hC
          have h3: (2:ℝ)^J.card* (1/4:ℝ)^J.card=(1/2:ℝ)^J.card:=by
            rw [←mul_pow];norm_num
          calc (2:ℝ)^J.card* (1/16:ℝ)^s
              =(2:ℝ)^J.card* (1/4:ℝ)^ (2*s):=by rw [h1]
            _≤ (2:ℝ)^J.card* (1/4:ℝ)^J.card:=mul_le_mul_of_nonneg_left h2 (by positivity)
            _=(1/2:ℝ)^J.card:=h3
      _≤ (c_avoid*a2^2)/ (48* (n:ℝ)):=dW
      _≤H/4:=by
          have : (c_avoid*a2^2)/ (48* (n:ℝ))=(c_avoid*a2^2/ (12* (n:ℝ)))/4:=by ring
          linarith
end OutsideTargets
section Assembly
private lemma f0 {n:ℕ} (hn:100000000≤n)
    (h1:100/a3≤𝒢 (n:ℝ))
    (h2: (40000:ℝ)* (2*a4^2/a6)/ ((c_avoid*a3)^2* (n:ℝ)^ ((1:ℝ)/4))≤1/16)
    (h3: (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50)≤ (1/200:ℝ)/𝒢 (n:ℝ))
    (h4: (2/a3)* (n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50)≤a2*𝒢 (n:ℝ))
    (h5: (n:ℝ)^ (-(33:ℝ)/50)<c_avoid*a2/𝒢 (n:ℝ))
    (h6: (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50)≤ (a6^2/ (16*a4))/𝒢 (n:ℝ))
    (h7: (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50)< (c_avoid^2*a2/20000)/𝒢 (n:ℝ))
    (h8: (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50)≤ (c_avoid*a2/200)/𝒢 (n:ℝ))
    (h9:400*a4/c_avoid≤𝒢 (n:ℝ))
    (d1:∀m:ℕ,a2*𝒢 (n:ℝ)≤ (m:ℝ)→ (1/2:ℝ)^m≤ (c_avoid*a2^2)/ (48* (n:ℝ)))
    (S:Set (Alt n)) (dW:ProdFree S)
    (cr:∀ (z:Fin n) (K:Set (Fin n)),(extremalFamily z K).ncard≤S.ncard)
    (x:Fin n) (I:Set (Fin n))
    (bS: ((S\extremalFamily x I).ncard:ℝ)/ (𝒪 (Alt n):ℝ)< (n:ℝ)^ (-(33:ℝ)/50)):
    ∃ (J:Set (Fin n)),S⊆extremalFamily x J:=by
  classical
  let Sf:Finset (Alt n):=S.toFinset
  let If:Finset (Fin n):=I.toFinset
  have a0: (Sf:Set (Alt n))=S:=𝔹 S
  have af:∀ (z:Fin n) (Kf:Finset (Fin n)),
      ((𝒞.filter fun π:Alt n=>π.1 z∈Kf∧∀a∈Kf,π.1 a∉Kf):Set (Alt n))=
        extremalFamily z (Kf:Set (Fin n)):=by
    intro z Kf;ext π
    simp only [𝔡,𝒜,𝒥,true_and,extremalFamily,𝔸,
      𝔳,𝔪]
    constructor
    · rintro ⟨h1,h2⟩;exact ⟨h1,fun y ⟨a,ha,d6⟩=>d6▸h2 a ha⟩
    · rintro ⟨h1,h2⟩;exact ⟨h1,fun a ha=>h2 ⟨a,ha,rfl⟩⟩
  have bW:∀ (z:Fin n) (Kf:Finset (Fin n)),
      (𝒞.filter fun π:Alt n=>π.1 z∈Kf∧∀a∈Kf,π.1 a∉Kf).card≤Sf.card:=by
    intro z Kf
    have h1:=cr z (Kf:Set (Fin n))
    rw [←af z Kf,←a0,𝔃,𝔃] at h1
    exact h1
  have ba:μ (Sf\𝒞.filter fun π:Alt n=>π.1 x∈If∧∀a∈If,π.1 a∉If)<
      (n:ℝ)^ (-(33:ℝ)/50):=by
    unfold μ
    rw [←𝔃,𝕭,a0,af x If,𝔹 I]
    exact bS
  let p (j:Fin n):ℝ:=
    ((Sf.filter fun π=>π.1 x=j).card:ℝ)/ ((𝒞.filter fun π:Alt n=>π.1 x=j).card:ℝ)
  let Jf:Finset (Fin n):=𝒞.filter fun j=>a3≤p j
  let Ff:Finset (Alt n):=𝒞.filter fun π:Alt n=>π.1 x∈Jf∧∀a∈Jf,π.1 a∉Jf
  obtain ⟨ar,aa,an,da,ab⟩:=
    j2 (by omega) h3 h4 h5 Sf (by rwa [a0]) bW x If ba
  have bP:∀j∈Jf,a3≤p j:=fun j hj=> (𝒜.mp hj).2
  have bc:∀y∉Jf,p y<a3:=fun y hy=>by
    by_contra aS;push Not at aS
    exact hy (𝒜.mpr ⟨𝒥 _,aS⟩)
  have df:=jq hn h1 h2 Sf (by rwa [a0]) x Jf ar aa an bP (ab.trans h6)
  have dN:=iz (by omega) h9 Sf x Jf ar aa an bc (ab.trans_lt h7)
  have dP:=gs (by omega) Sf (by rwa [a0]) x Jf ar aa an
    (ab.trans h8) (d1 Jf.card aa)
  let Y:=(𝒞\Jf).filter fun y=>
    (Jf.card:ℝ)^2/4≤
      (((Jf×ˢ Jf).filter fun p=>
        (c_avoid/3)/ ((n:ℝ)* ((n:ℝ)-1))≤μ ((Ff\Sf).filter fun π=>π.1 x=p.2∧π.1 p.1=y)).card:ℝ)
  have cf:Sf\Ff⊆
      ((Sf\Ff).filter fun σ=>σ.1 x∈Jf)∪
      ((Sf.filter fun σ=>σ.1 x∈Y)∪ (Sf.filter fun σ=>σ.1 x∉Jf∧σ.1 x∉Y)):=by
    intro σ hσ
    have aP:=(𝒦.mp hσ).1
    by_cases h1:σ.1 x∈Jf
    · exact 𝒵 _ (𝒜.mpr ⟨hσ,h1⟩)
    · by_cases h2:σ.1 x∈Y
      · exact 𝒬 _ (𝒵 _ (𝒜.mpr ⟨aP,h2⟩))
      · exact 𝒬 _ (𝒬 _ (𝒜.mpr ⟨aP,h1,h2⟩))
  have dc:μ (Sf\Ff)≤ (3/4:ℝ)*μ (Ff\Sf):=by
    have h1:=(aG cf).trans ((b6 _ _).trans (add_le_add le_rfl (b6 _ _)))
    linarith
  have aN:μ (Sf\Ff)=0:=by
    have dS:0≤μ (Sf\Ff):=bt _
    have dL:0≤μ (Ff\Sf):=bt _
    linarith
  have aW: (Sf\Ff).card=0:=by
    unfold μ at aN
    have ct: (𝒪 (Alt n):ℝ)≠0:=by exact_mod_cast (bb (by omega)).ne'
    have h0: ((Sf\Ff).card:ℝ)=0:=(div_eq_zero_iff.mp aN).resolve_right ct
    exact_mod_cast h0
  have ca:Sf⊆Ff:=𝕙.mp (𝕳.mp aW)
  refine ⟨(Jf:Set (Fin n)), ?_⟩
  rw [←a0,←af x Jf]
  exact 𝕬.mpr ca
end Assembly
end OMA.fc
theorem kx:OMA.bg.H3:=by
  open OMA.fc in
  have eb:∀ᶠ n:ℕ in 𝒾,100000000≤n:=𝓈 _
  have ar:𝓼 (fun n:ℕ=>𝒢 (n:ℝ)) 𝒾 𝒾:=
    (𝕵).comp tendsto_natCast_atTop_atTop
  have df:𝓼 (fun n:ℕ=> (n:ℝ)^ ((1:ℝ)/4)) 𝒾 𝒾:=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  have dL:𝓼 (fun n:ℕ=> (n:ℝ)^ (-(4:ℝ)/25)) 𝒾 (nhds 0):=by
    simpa [𝕊,neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4/25)).comp tendsto_natCast_atTop_atTop
  have h1:∀ᶠ n:ℕ in 𝒾,100/a3≤𝒢 (n:ℝ):=
    ar.eventually (𝓈 _)
  have h9:∀ᶠ n:ℕ in 𝒾,400*a4/c_avoid≤𝒢 (n:ℝ):=
    ar.eventually (𝓈 _)
  have h2:∀ᶠ n:ℕ in 𝒾,
      (40000:ℝ)* (2*a4^2/a6)/ ((c_avoid*a3)^2* (n:ℝ)^ ((1:ℝ)/4))≤1/16:=by
    have ht:𝓼 (fun n:ℕ=>
        (40000:ℝ)* (2*a4^2/a6)/ ((c_avoid*a3)^2* (n:ℝ)^ ((1:ℝ)/4)))
        𝒾 (nhds 0):=by
      have dc:0< (c_avoid*a3)^2:=sq_pos_of_pos (mul_pos ak aL)
      have es:𝓼 (fun n:ℕ=> (c_avoid*a3)^2* (n:ℝ)^ ((1:ℝ)/4))
          𝒾 𝒾:=
        𝓼.const_mul_atTop dc df
      exact tendsto_const_nhds.div_atTop es
    exact ht.eventually (Iic_mem_nhds (by norm_num))
  have ab:∀C> (0:ℝ),∀ᶠ n:ℕ in 𝒾,(n:ℝ)^ (-(33:ℝ)/50)<C/𝒢 (n:ℝ):=by
    intro C hC
    filter_upwards [𝓈 1,dL.eventually (Iio_mem_nhds hC)] with n hn d6
    have a0: (0:ℝ)< (n:ℝ):=by exact_mod_cast hn
    have an:0<𝒢 (n:ℝ):=𝓗.mpr a0
    rw [lt_div_iff₀ an,𝔱,←𝕻 a0]
    have ey:-(33:ℝ)/50+1/2=-(4:ℝ)/25:=by norm_num
    rwa [ey]
  have af:0<1+200/a3:=by have :=aL;positivity
  have h3:∀ᶠ n:ℕ in 𝒾,
      (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50)≤ (1/200:ℝ)/𝒢 (n:ℝ):=by
    filter_upwards [ab ((1/200:ℝ)/ (1+200/a3)) (by positivity)] with n hn
    have :=mul_le_mul_of_nonneg_left hn.le af.le
    have heq: (1+200/a3)* ((1/200:ℝ)/ (1+200/a3)/𝒢 (n:ℝ))=
        (1/200:ℝ)/𝒢 (n:ℝ):=by field_simp
    linarith
  have h4:∀ᶠ n:ℕ in 𝒾,
      (2/a3)* (n:ℝ)* (n:ℝ)^ (-(33:ℝ)/50)≤a2*𝒢 (n:ℝ):=by
    have aa:0<a2/ (2/a3):=by unfold a2;have :=aL;positivity
    filter_upwards [𝓈 1,ab (a2/ (2/a3)) aa] with n hn d6
    have a0: (0:ℝ)< (n:ℝ):=by exact_mod_cast hn
    have an:0<𝒢 (n:ℝ):=𝓗.mpr a0
    have h1:=mul_le_mul_of_nonneg_left d6.le (show 0≤ (2/a3)* (n:ℝ) by have :=aL;positivity)
    have h2: (2/a3)* (n:ℝ)* (a2/ (2/a3)/𝒢 (n:ℝ))=a2*𝒢 (n:ℝ):=by
      have hv:=aL.ne'
      have hu:=an.ne'
      field_simp;rw [𝓾 a0.le];ring
    linarith
  have h5:∀ᶠ n:ℕ in 𝒾,(n:ℝ)^ (-(33:ℝ)/50)<c_avoid*a2/𝒢 (n:ℝ):=
    ab (c_avoid*a2) (by unfold a2;exact mul_pos ak (by norm_num))
  have h6:∀ᶠ n:ℕ in 𝒾,
      (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50)≤ (a6^2/ (16*a4))/𝒢 (n:ℝ):=by
    have aa:0< (a6^2/ (16*a4))/ (1+200/a3):=by
      unfold a4;have :=bq;positivity
    filter_upwards [ab _ aa] with n hn
    have :=mul_le_mul_of_nonneg_left hn.le af.le
    have heq: (1+200/a3)* ((a6^2/ (16*a4))/ (1+200/a3)/𝒢 (n:ℝ))=
        (a6^2/ (16*a4))/𝒢 (n:ℝ):=by field_simp
    linarith
  have h7:∀ᶠ n:ℕ in 𝒾,
      (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50)< (c_avoid^2*a2/20000)/𝒢 (n:ℝ):=by
    have aa:0< (c_avoid^2*a2/20000)/ (1+200/a3):=by
      unfold a2;have :=ak;positivity
    filter_upwards [ab _ aa] with n hn
    have :=mul_lt_mul_of_pos_left hn af
    have heq: (1+200/a3)* ((c_avoid^2*a2/20000)/ (1+200/a3)/𝒢 (n:ℝ))=
        (c_avoid^2*a2/20000)/𝒢 (n:ℝ):=by field_simp
    linarith
  have h8:∀ᶠ n:ℕ in 𝒾,
      (1+200/a3)* (n:ℝ)^ (-(33:ℝ)/50)≤ (c_avoid*a2/200)/𝒢 (n:ℝ):=by
    have aa:0< (c_avoid*a2/200)/ (1+200/a3):=by
      unfold a2;have :=ak;positivity
    filter_upwards [ab _ aa] with n hn
    have :=mul_le_mul_of_nonneg_left hn.le af.le
    have heq: (1+200/a3)* ((c_avoid*a2/200)/ (1+200/a3)/𝒢 (n:ℝ))=
        (c_avoid*a2/200)/𝒢 (n:ℝ):=by field_simp
    linarith
  have fw:∀ᶠ n:ℕ in 𝒾,∀m:ℕ,a2*𝒢 (n:ℝ)≤ (m:ℝ)→
      (1/2:ℝ)^m≤ (c_avoid*a2^2)/ (48* (n:ℝ)):=by
    have ea:∀ᶠ n:ℕ in 𝒾,288/ (c_avoid*a2^5)≤𝒢 (n:ℝ):=
      ar.eventually (𝓈 _)
    filter_upwards [𝓈 1,ea] with n hn hh m hm
    have a0: (0:ℝ)< (n:ℝ):=by exact_mod_cast hn
    have an:0<𝒢 (n:ℝ):=𝓗.mpr a0
    have hr: ((m:ℝ)^3)/6≤ (2:ℝ)^m:=by
      have dS:∀r:ℕ,r^3≤6*2^r:=by
        intro r
        induction r with
        | zero=>norm_num
        | succ k ih=>
          rcases lt_or_ge k 4 with hk | hk
          · interval_cases k<;>norm_num
          · have hA:4*k≤k^2:=by nlinarith
            have hB:4*k^2≤k^3:=by nlinarith
            have h1: (k+1)^3≤2*k^3:=by nlinarith
            have h2:6*2^ (k+1)=2* (6*2^k):=by rw [pow_succ];ring
            linarith
      have hR: (m:ℝ)^3≤6* (2:ℝ)^m:=by exact_mod_cast dS m
      linarith
    have hE: (a2*𝒢 (n:ℝ))^3≤ (m:ℝ)^3:=
      pow_le_pow_left₀ (by unfold a2;positivity) hm 3
    have hz:48* (n:ℝ)/ (c_avoid*a2^2)≤ (2:ℝ)^m:=by
      have aS:0<a2:=by unfold a2;norm_num
      have h1:48* (n:ℝ)/ (c_avoid*a2^2)≤ (a2*𝒢 (n:ℝ))^3/6:=by
        rw [div_le_div_iff₀ (mul_pos ak (sq_pos_of_pos aS)) (by norm_num)]
        have ei: (a2*𝒢 (n:ℝ))^3=a2^3* (n:ℝ)*𝒢 (n:ℝ):=by
          have : (𝒢 (n:ℝ))^3=𝒢 (n:ℝ)* (𝒢 (n:ℝ))^2:=by ring
          rw [mul_pow,this,𝓾 a0.le];ring
        rw [ei]
        have hmul:=(div_le_iff₀ (mul_pos ak (pow_pos aS 5))).mp hh
        have ho:=mul_le_mul_of_nonneg_right hmul a0.le
        nlinarith
      linarith
    have dW: (0:ℝ)< (2:ℝ)^m:=by positivity
    rw [one_div,inv_pow,inv_le_comm₀ dW (by unfold a2;have :=ak;positivity)]
    have hinv: ((c_avoid*a2^2)/ (48* (n:ℝ)))⁻¹=48* (n:ℝ)/ (c_avoid*a2^2):=by
      rw [inv_div]
    rwa [hinv]
  filter_upwards [eb,h1,h2,h3,h4,h5,h6,h7,h8,h9,fw] with
    n hn bc bP bS bW ca cf cr ct d1 aW
  intro S da ba hex
  obtain ⟨x,I,ec⟩:=hex
  rcases ec with eA | hinv
  · obtain ⟨J,hJ⟩:=f0 hn bc bP bS bW ca cf cr ct d1 aW S da ba x I eA
    exact ⟨x,J,Or.inl hJ⟩
  ·
    let S':Set (alternatingGroup (Fin n)):=S.image (·⁻¹)
    have eD:Green4.ProdFree S':=OMA.bg.cz da
    have dN:S'.ncard=S.ncard:=𝔣 S inv_injective
    have ek:∀ (z:Fin n) (K:Set (Fin n)),(Green4.extremalFamily z K).ncard≤S'.ncard:=by
      intro z K;rw [dN];exact ba z K
    have dP: (S'\Green4.extremalFamily x I).ncard=
        (S\ (Green4.extremalFamily x I).image (·⁻¹)).ncard:=by
      have eB: (S\ (Green4.extremalFamily x I).image (·⁻¹)).image (·⁻¹)=S'\Green4.extremalFamily x I:=by
        ext π
        simp only [S',𝔪,Set.mem_diff]
        constructor
        · rintro ⟨σ,⟨aN,aP⟩,rfl⟩
          exact ⟨⟨σ,aN,rfl⟩,fun eC=>aP ⟨σ⁻¹,eC,inv_inv σ⟩⟩
        · rintro ⟨⟨σ,aN,rfl⟩,aP⟩
          exact ⟨σ,⟨aN,by rintro ⟨τ,hl,h0⟩;exact aP (inv_injective (h0.trans (inv_inv σ).symm)▸hl)⟩,rfl⟩
      rw [←eB,𝔣 _ inv_injective]
    have ej: ((S'\Green4.extremalFamily x I).ncard:ℝ)/𝒪 (alternatingGroup (Fin n))<
        (n:ℝ)^ (-(33:ℝ)/50):=by
      rwa [dP]
    obtain ⟨J,hJ⟩:=f0 hn bc bP bS bW ca cf cr ct d1 aW S' eD ek x I ej
    refine ⟨x,J,Or.inr ?_⟩
    intro σ hσ
    have hσ':σ⁻¹∈Green4.extremalFamily x J:=hJ ⟨σ,hσ,rfl⟩
    exact ⟨σ⁻¹,hσ',inv_inv σ⟩
end
theorem OMA.solution:type_of%@Green4.large_green_4:=
  OMA.bg.main ku kv kx
