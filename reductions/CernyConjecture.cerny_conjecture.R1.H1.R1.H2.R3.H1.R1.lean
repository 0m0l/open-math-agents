import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-!
# Short three-state images and the remaining small orders
Credit: @AlanCostanza (reduction). Adapted from @wzcxykcywl233
(CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R3, PR #177597, and CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H1.R1,
Apache-2.0). The coloring arguments are from cerny-proof-notes §50.
Fiber collision and singleton lemmas via @neiam00 (#174417).
The earlier parent reduction is due to @NicholasWierenga (#141382).
Changes: separate the final pair estimate, apply it to a three-state image,
combine with the four- and five-image bounds and split the residual range.
-/
namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H1_R1
open Finset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem one_ok :
  let mate (a b i j : Fin 5) : Prop :=
    (i=a ∧ j=b) ∨ (i=b ∧ j=a)
  let one (a b i : Fin 5) : Fin 5 :=
    if i=b then a else i
  ∀ (a b : Fin 5), a≠b → (univ.image (one a b)).card=4 ∧ ∀ i j,one a b i=one a b j → i=j ∨ mate a b i j := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem two_ok :
  let mate (a b i j : Fin 5) : Prop :=
    (i=a ∧ j=b) ∨ (i=b ∧ j=a)
  let two (a b c d i : Fin 5) : Fin 5 :=
    if i=b then a else if i=d then c else i
  ∀ (a b c d : Fin 5), a≠b → a≠d → c≠b → c≠d → b≠d → (univ.image (two a b c d)).card=3 ∧ ∀ i j,two a b c d i=two a b c d j → i=j ∨ mate a b i j ∨ mate c d i j ∨ (a=c ∧ mate b d i j) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem paint :
  let edge4 (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
    if i=j then true else
    let lo := min i.val j.val
    let hi := max i.val j.val
    b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
       else if lo=1 then (if hi=2 then 3 else 4) else 5)
  ∀ b : Fin 6 → Bool, (∀ i j k : Fin 4,edge4 b i j=true ∨ edge4 b i k=true ∨ edge4 b j k=true) → ∃ p : Fin 4→Fin 2, ∀ i j,p i=p j → edge4 b i j=true := by
  decide +kernel

/- A five-state image gives three successive pair-compression budgets.
The last pair is colored on the actual four-state image reached by the word. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem five_word_cost {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ 12*v.length+11*Fintype.card Q-34 := by
  classical
  let mate (a b i j : Fin 5) : Prop :=
    (i=a ∧ j=b) ∨ (i=b ∧ j=a)

  let one (a b i : Fin 5) : Fin 5 :=
    if i=b then a else i

  let two (a b c d i : Fin 5) : Fin 5 :=
    if i=b then a else if i=d then c else i

  let edge4 (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
    if i=j then true else
    let lo := min i.val j.val
    let hi := max i.val j.val
    b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
       else if lo=1 then (if hi=2 then 3 else 4) else 5)

  let Cheap (M : DFA α Q) (B : ℕ) (x y : Q) : Prop :=
    ∃ w : List α,w.length ≤ B ∧ M.evalFrom x w=M.evalFrom y w

  let PairIn (M : DFA α Q) (k B : ℕ) : Prop :=
    ∀ e : Fin k → Q,Function.Injective e → ∃ i j,i≠j ∧ Cheap M B (e i) (e j)

  have cheapRefl (M : DFA α Q) (B : ℕ) (x : Q) : Cheap M B x x := ⟨[],by simp,rfl⟩

  have cheapSymm {M : DFA α Q} {B : ℕ} {x y : Q} (h : Cheap M B x y) : Cheap M B y x := by
    obtain ⟨u,ul,eq⟩ := h
    exact ⟨u,ul,eq.symm⟩

  have pack (M : DFA α Q) (e : Fin 5 → Q) (p : Fin 5 → Fin 5) (k B : ℕ)
      (size : (univ.image p).card=k)
      (merge : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
      ∃ c : Fin 5 → Fin k,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
    classical
    let P := univ.image p
    let ix : P ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact size)
    let pick (i : Fin 5) : P := ⟨p i,mem_image_of_mem _ (mem_univ _)⟩
    refine ⟨fun i => ix (pick i),?_,fun i j h => merge i j (congrArg Subtype.val (ix.injective h))⟩
    intro y
    obtain ⟨i,_,hi⟩ := mem_image.mp (ix.symm y).property
    have eq : pick i=ix.symm y := Subtype.ext hi
    exact ⟨i,by simp [eq]⟩

  have flip {M : DFA α Q} {B : ℕ} {e : Fin 5 → Q} {a b i j : Fin 5}
      (edge : Cheap M B (e a) (e b)) (matchEdge : mate a b i j) :
      Cheap M B (e i) (e j) := by
    rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge
    · exact (cheapSymm edge)

  have colorFour (M : DFA α Q) (e : Fin 5 → Q) (ei : Function.Injective e) (B : ℕ)
      (hit : PairIn M 5 B) :
      ∃ c : Fin 5 → Fin 4,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
    obtain ⟨a,b,ab,edge⟩ := hit e ei
    obtain ⟨card,classes⟩ := one_ok a b ab
    apply pack M e _ _ B card
    intro i j eq
    rcases classes i j eq with rfl|pair
    · exact cheapRefl _ _ _
    · exact flip edge pair

  have twoColors (M : DFA α Q) (e : Fin 5 → Q) (B : ℕ) (a b c d : Fin 5)
      (ab : a≠b) (ad : a≠d) (cb : c≠b) (cd : c≠d) (bd : b≠d)
      (first : Cheap M B (e a) (e b)) (second : Cheap M B (e c) (e d))
      (together : a=c → Cheap M B (e b) (e d)) :
      ∃ col : Fin 5 → Fin 3,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
    obtain ⟨card,classes⟩ := two_ok a b c d ab ad cb cd bd
    apply pack M e _ _ B card
    intro i j eq
    rcases classes i j eq with rfl|p|p|⟨same,p⟩
    · exact cheapRefl _ _ _
    · exact flip first p
    · exact flip second p
    · exact flip (together same) p

  have colorThree (M : DFA α Q) (e : Fin 5 → Q) (ei : Function.Injective e) (B : ℕ)
      (hit : PairIn M 4 B) :
      ∃ col : Fin 5 → Fin 3,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
    have away (x : Fin 5) : ∃ a b : Fin 5,a≠b ∧ a≠x ∧ b≠x ∧ Cheap M B (e a) (e b) := by
      obtain ⟨i,j,diff,edge⟩ := hit (e ∘ x.succAbove) (ei.comp Fin.succAbove_right_injective)
      exact ⟨_,_,fun eq => diff (Fin.succAbove_right_injective eq),Fin.succAbove_ne x i,
        Fin.succAbove_ne x j,edge⟩
    obtain ⟨a,b,ab,_,_,first⟩ := away 0
    obtain ⟨c,d,cd,ca,da,second⟩ := away a
    by_cases sep : c≠b ∧ d≠b
    · exact twoColors M e B a b c d ab da.symm sep.1 cd sep.2.symm first second (fun eq => (ca eq.symm).elim)
    have join (a b c d : Fin 5) (cd : c≠d) (ca : c≠a) (da : d≠a) (no : ¬(c≠b ∧ d≠b))
        (edge : Cheap M B (e c) (e d)) : ∃ u,u≠a ∧ u≠b ∧ Cheap M B (e b) (e u) := by
      by_cases eq : c=b
      · subst c;exact ⟨d,da,cd.symm,edge⟩
      · have v : d=b := by by_contra h;exact no ⟨eq,h⟩
        subst d;exact ⟨c,ca,eq,(cheapSymm edge)⟩
    obtain ⟨u,ua,ub,bu⟩ := join a b c d cd ca da sep second
    obtain ⟨s,t,st,sb,tb,third⟩ := away b
    by_cases sep2 : s≠a ∧ t≠a
    · exact twoColors M e B a b s t ab sep2.2.symm sb st tb.symm first third (fun eq => (sep2.1 eq.symm).elim)
    obtain ⟨v,vb,va,av⟩ := join b a s t st sb tb sep2 third
    by_cases uv : u=v
    · subst v
      exact twoColors M e B a b a u ab ua.symm ab ua.symm ub.symm first av (fun _ => bu)
    · exact twoColors M e B b u a v ub.symm vb.symm ua.symm va.symm uv bu av (fun eq => (ab eq.symm).elim)

  have drop (M : DFA α Q) (k B : ℕ) (hit : PairIn M k B)
      (T : Finset Q) (le : T.card ≤ k) : ∃ u : List α,u.length ≤ B ∧
        (T.image (fun x => M.evalFrom x u)).card ≤ k-1 := by
    classical
    by_cases small : T.card<k
    · exact ⟨[],by simp,by simpa using (show T.card ≤ k-1 by omega)⟩
    have sz : T.card=k := by omega
    let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    obtain ⟨i,j,diff,u,ul,eq⟩ := hit (fun i => (ix.symm i).val)
      (fun _ _ h => ix.symm.injective (Subtype.ext h))
    refine ⟨u,ul,?_⟩
    let a (x : Q) := M.evalFrom x u
    have less : (T.image a).card<T.card := lt_of_le_of_ne card_image_le (fun h =>
      diff (ix.symm.injective (Subtype.ext ((card_image_iff.mp h) (ix.symm i).property (ix.symm j).property eq))))
    change (T.image a).card ≤ k-1
    omega

  have rankTwoOfTower (M : DFA α Q) (hn : 5 ≤ Fintype.card Q)
      (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5)
      (a : PairIn M 5 (v.length+Fintype.card Q-4))
      (b : PairIn M 4 (2*v.length+2*Fintype.card Q-7))
      (c : PairIn M 3 (3*v.length+3*Fintype.card Q-9)) :
      ∃ u : List α,(univ.image (fun q => M.evalFrom q u)).card ≤ 2 ∧
        u.length ≤ 7*v.length+6*Fintype.card Q-20 := by
    obtain ⟨u,ul,hu⟩ := drop M 5 _ a _ hv
    obtain ⟨w,wl,hw⟩ := drop M 4 _ b _ hu
    obtain ⟨z,zl,hz⟩ := drop M 3 _ c _ hw
    exact ⟨v++u++w++z,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hz,
      by simp only [List.length_append];omega⟩

  have everyThree (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (x y z : Q) :
      Cheap M B x y ∨ Cheap M B x z ∨ Cheap M B y z := by
    classical
    by_contra! bad
    obtain ⟨xy,xz,yz⟩ := bad
    have xy' : ¬ Cheap M B y x := fun a => xy (cheapSymm a)
    have xz' : ¬ Cheap M B z x := fun a => xz (cheapSymm a)
    have yz' : ¬ Cheap M B z y := fun a => yz (cheapSymm a)
    have nxy : x≠y := fun e => xy (e ▸ cheapRefl _ _ _)
    have nxz : x≠z := fun e => xz (e ▸ cheapRefl _ _ _)
    have nyz : y≠z := fun e => yz (e ▸ cheapRefl _ _ _)
    have nyx := nxy.symm
    have nzx := nxz.symm
    have nzy := nyz.symm
    let s : Fin 3→Q := ![x,y,z]
    have si : Function.Injective s := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all [s]
    obtain ⟨i,j,diff,ed⟩ := h s si
    fin_cases i <;> fin_cases j <;> simp_all [s]

  have color (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (e : Fin 4→Q) :
      ∃ p : Fin 4→Fin 2,∀ i j,p i=p j → Cheap M B (e i) (e j) := by
    classical
    let bit (i j : Fin 4) := decide (Cheap M B (e i) (e j))
    let b : Fin 6→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 1 2,bit 1 3,bit 2 3]
    have sym (i j : Fin 4) : Cheap M B (e i) (e j) ↔ Cheap M B (e j) (e i) :=
      ⟨cheapSymm,cheapSymm⟩
    have eqv (i j : Fin 4) : edge4 b i j=true ↔ Cheap M B (e i) (e j) := by
      fin_cases i <;> fin_cases j <;>
        first | exact iff_of_true (by rfl) (cheapRefl _ _ _)
              | simpa [edge4,b,bit] using sym _ _

    have ok : ∀ i j k : Fin 4,edge4 b i j=true ∨ edge4 b i k=true ∨ edge4 b j k=true := by
      intro i j k
      simpa only [eqv] using everyThree M h (e i) (e j) (e k)
    obtain ⟨p,hp⟩ := paint b ok
    exact ⟨p,fun i j he => (eqv i j).mp (hp i j he)⟩

  have labels (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
      (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
      ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
    classical
    let S := univ.image (fun q => M.evalFrom q v)
    obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
    let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
    exact ⟨fun i => (ix.symm i).val,fun _ _ eq => ix.symm.injective (Subtype.ext eq),c,by simp [c]⟩

  have step (M : DFA α Q) (hs : M.IsSynchronizing) {r k : ℕ} (hk : 2≤k)
      (e : Fin r→Q) (v : List α) (c : Q→Fin r) (ent : ∀ q,M.evalFrom q v=e (c q))
      (p : Fin r→Fin k) (B : ℕ) (easy : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
      PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
    classical
    intro s _
    have collision : ∃ u : List α,u.length≤Fintype.card Q-k+1 ∧
        ¬ Function.Injective (fun i => p (c (M.evalFrom (s i) u))) := by
      by_cases full : Function.Surjective (p ∘ c)
      · simpa using OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.short_fiber_collision M hs (p ∘ c) full s (by simpa)
      · refine ⟨[],by simp,?_⟩
        intro inj
        apply full
        intro y
        obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj y
        exact ⟨s x,by simpa using hx⟩
    obtain ⟨u,ul,bad⟩ := collision
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,diff⟩ := bad
    obtain ⟨z,zl,hit⟩ := easy _ _ eq
    exact ⟨i,j,diff,u++v++z,by simp only [List.length_append];omega,
      by simpa only [DFA.evalFrom_of_append,ent] using hit⟩

  have reset (M : DFA α Q) (hs : M.IsSynchronizing)
      (hn : 5≤Fintype.card Q) (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤12*v.length+11*Fintype.card Q-34 := by
    classical
    obtain ⟨e,ei,c,ent⟩ := labels M v 5 hn hv
    have a := step M hs (k:=5) (by decide) e v c ent id 0
      (fun i j eq => by change i=j at eq;subst j;exact cheapRefl _ _ _)
    rw [show v.length+(Fintype.card Q-5+1)+0=v.length+Fintype.card Q-4 by omega] at a
    obtain ⟨p,_,cp⟩ := colorFour M e ei _ a
    have b := step M hs (k:=4) (by decide) e v c ent p _ cp
    rw [show v.length+(Fintype.card Q-4+1)+(v.length+Fintype.card Q-4)=2*v.length+2*Fintype.card Q-7 by omega] at b
    obtain ⟨q,_,cq⟩ := colorThree M e ei _ b
    have d := step M hs (k:=3) (by decide) e v c ent q _ cq
    rw [show v.length+(Fintype.card Q-3+1)+(2*v.length+2*Fintype.card Q-7)=3*v.length+3*Fintype.card Q-9 by omega] at d
    obtain ⟨u,ul,ru⟩ := drop M 5 _ a _ hv
    let z := v++u
    have rz : (univ.image (fun q => M.evalFrom q z)).card≤4 := by
      simpa [z,image_image,Function.comp_def,DFA.evalFrom_of_append] using ru
    obtain ⟨f,_,g,ent4⟩ := labels M z 4 (by omega) rz
    obtain ⟨paint,easy⟩ := color M d f
    have pair := step M hs (k:=2) (by decide) f z g ent4 paint _ easy
    obtain ⟨w,rw2,wl⟩ := rankTwoOfTower M hn v hv a b d
    obtain ⟨fin,fl,stop⟩ := drop M 2 _ pair _ rw2
    have zl : z.length≤2*v.length+Fintype.card Q-4 := by
      simp only [z,List.length_append];omega
    refine ⟨w++fin,OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using stop),?_⟩
    simp only [List.length_append]
    omega

  exact reset M hs hn v hv


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem four_word_cost {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 4 ≤ Fintype.card Q) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 7*v.length+6*Fintype.card Q-14 := by
  classical
  let edge4 (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
    if i=j then true else
    let lo := min i.val j.val
    let hi := max i.val j.val
    b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
       else if lo=1 then (if hi=2 then 3 else 4) else 5)

  let Cheap (M : DFA α Q) (B : ℕ) (x y : Q) : Prop :=
    ∃ w : List α,w.length ≤ B ∧ M.evalFrom x w=M.evalFrom y w

  let PairIn (M : DFA α Q) (k B : ℕ) : Prop :=
    ∀ e : Fin k → Q,Function.Injective e → ∃ i j,i≠j ∧ Cheap M B (e i) (e j)

  have cheapRefl (M : DFA α Q) (B : ℕ) (x : Q) : Cheap M B x x := ⟨[],by simp,rfl⟩

  have cheapSymm {M : DFA α Q} {B : ℕ} {x y : Q} (h : Cheap M B x y) : Cheap M B y x := by
    obtain ⟨u,ul,eq⟩ := h
    exact ⟨u,ul,eq.symm⟩

  have drop (M : DFA α Q) (k B : ℕ) (hit : PairIn M k B)
      (T : Finset Q) (le : T.card ≤ k) : ∃ u : List α,u.length ≤ B ∧
        (T.image (fun x => M.evalFrom x u)).card ≤ k-1 := by
    classical
    by_cases small : T.card<k
    · exact ⟨[],by simp,by simpa using (show T.card ≤ k-1 by omega)⟩
    have sz : T.card=k := by omega
    let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    obtain ⟨i,j,diff,u,ul,eq⟩ := hit (fun i => (ix.symm i).val)
      (fun _ _ h => ix.symm.injective (Subtype.ext h))
    refine ⟨u,ul,?_⟩
    let a (x : Q) := M.evalFrom x u
    have less : (T.image a).card<T.card := lt_of_le_of_ne card_image_le (fun h =>
      diff (ix.symm.injective (Subtype.ext ((card_image_iff.mp h) (ix.symm i).property (ix.symm j).property eq))))
    change (T.image a).card ≤ k-1
    omega

  have everyThree (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (x y z : Q) :
      Cheap M B x y ∨ Cheap M B x z ∨ Cheap M B y z := by
    classical
    by_contra! bad
    obtain ⟨xy,xz,yz⟩ := bad
    have xy' : ¬ Cheap M B y x := fun a => xy (cheapSymm a)
    have xz' : ¬ Cheap M B z x := fun a => xz (cheapSymm a)
    have yz' : ¬ Cheap M B z y := fun a => yz (cheapSymm a)
    have nxy : x≠y := fun e => xy (e ▸ cheapRefl _ _ _)
    have nxz : x≠z := fun e => xz (e ▸ cheapRefl _ _ _)
    have nyz : y≠z := fun e => yz (e ▸ cheapRefl _ _ _)
    have nyx := nxy.symm
    have nzx := nxz.symm
    have nzy := nyz.symm
    let s : Fin 3→Q := ![x,y,z]
    have si : Function.Injective s := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all [s]
    obtain ⟨i,j,diff,ed⟩ := h s si
    fin_cases i <;> fin_cases j <;> simp_all [s]

  have color (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (e : Fin 4→Q) :
      ∃ p : Fin 4→Fin 2,∀ i j,p i=p j → Cheap M B (e i) (e j) := by
    classical
    let bit (i j : Fin 4) := decide (Cheap M B (e i) (e j))
    let b : Fin 6→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 1 2,bit 1 3,bit 2 3]
    have sym (i j : Fin 4) : Cheap M B (e i) (e j) ↔ Cheap M B (e j) (e i) :=
      ⟨cheapSymm,cheapSymm⟩
    have eqv (i j : Fin 4) : edge4 b i j=true ↔ Cheap M B (e i) (e j) := by
      fin_cases i <;> fin_cases j <;>
        first | exact iff_of_true (by rfl) (cheapRefl _ _ _)
              | simpa [edge4,b,bit] using sym _ _

    have ok : ∀ i j k : Fin 4,edge4 b i j=true ∨ edge4 b i k=true ∨ edge4 b j k=true := by
      intro i j k
      simpa only [eqv] using everyThree M h (e i) (e j) (e k)
    obtain ⟨p,hp⟩ := paint b ok
    exact ⟨p,fun i j he => (eqv i j).mp (hp i j he)⟩

  have labels (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
      (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
      ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
    classical
    let S := univ.image (fun q => M.evalFrom q v)
    obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
    let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
    exact ⟨fun i => (ix.symm i).val,fun _ _ eq => ix.symm.injective (Subtype.ext eq),c,by simp [c]⟩

  have step (M : DFA α Q) (hs : M.IsSynchronizing) {r k : ℕ} (hk : 2≤k)
      (e : Fin r→Q) (v : List α) (c : Q→Fin r) (ent : ∀ q,M.evalFrom q v=e (c q))
      (p : Fin r→Fin k) (B : ℕ) (easy : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
      PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
    classical
    intro s _
    have collision : ∃ u : List α,u.length≤Fintype.card Q-k+1 ∧
        ¬ Function.Injective (fun i => p (c (M.evalFrom (s i) u))) := by
      by_cases full : Function.Surjective (p ∘ c)
      · simpa using OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.short_fiber_collision M hs (p ∘ c) full s (by simpa)
      · refine ⟨[],by simp,?_⟩
        intro inj
        apply full
        intro y
        obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj y
        exact ⟨s x,by simpa using hx⟩
    obtain ⟨u,ul,bad⟩ := collision
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,diff⟩ := bad
    obtain ⟨z,zl,hit⟩ := easy _ _ eq
    exact ⟨i,j,diff,u++v++z,by simp only [List.length_append];omega,
      by simpa only [DFA.evalFrom_of_append,ent] using hit⟩


  obtain ⟨e,ei,c,ent⟩ := labels M v 4 hn hv
  have a := step M hs (k:=4) (by decide) e v c ent id 0
    (fun i j eq => by change i=j at eq;subst j;exact cheapRefl _ _ _)
  rw [show v.length+(Fintype.card Q-4+1)+0=v.length+Fintype.card Q-3 by omega] at a
  obtain ⟨i,j,ij,edge⟩ := a e ei
  have threeTable : ∀ i j : Fin 4, i≠j → ∃ p : Fin 4→Fin 3,
      ∀ x y, p x=p y → x=y ∨ (x=i ∧ y=j) ∨ (x=j ∧ y=i) := by decide +kernel
  obtain ⟨p,hp⟩ := threeTable i j ij
  have easy (x y : Fin 4) (eq:p x=p y) : Cheap M (v.length+Fintype.card Q-3) (e x) (e y) := by
    rcases hp x y eq with h|⟨h,k⟩|⟨h,k⟩
    · rw [h];exact cheapRefl _ _ _
    · simpa only [h,k] using edge
    · simpa only [h,k] using cheapSymm edge
  have b := step M hs (k:=3) (by decide) e v c ent p _ easy
  rw [show v.length+(Fintype.card Q-3+1)+(v.length+Fintype.card Q-3)=2*v.length+2*Fintype.card Q-5 by omega] at b
  obtain ⟨col,hcol⟩ := color M b e
  have d := step M hs (k:=2) (by decide) e v c ent col _ hcol
  rw [show v.length+(Fintype.card Q-2+1)+(2*v.length+2*Fintype.card Q-5)=3*v.length+3*Fintype.card Q-6 by omega] at d
  obtain ⟨u,ul,hu⟩ := drop M 4 _ a _ hv
  obtain ⟨w,wl,hw⟩ := drop M 3 _ b _ hu
  obtain ⟨z,zl,hz⟩ := drop M 2 _ d _ hw
  refine ⟨v++u++w++z,OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hz),?_⟩
  simp only [List.length_append]
  omega

theorem finish_two {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (a : α)
    (ha : (Finset.univ.image (fun q => M.step q a)).card ≤ 5) (v : List α)
    (hv : (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ v.length +
        ((Fintype.card Q).choose 2 - max (Fintype.card Q - 5) (2 * Fintype.card Q - 15)) + 1 := by
  classical
  obtain ⟨P, hP, hN, hM, hcoll⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.collision_pool M a
  let E := Finset.univ.powersetCard 2 \ P
  have covers : ∀ x y, M.step x a ≠ M.step y a → {x,y} ∈ E := by
    intro x y hd
    have hxy : x ≠ y := fun h => hd (congrArg (fun z => M.step z a) h)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair hxy⟩,
      fun hp => hd (hcoll _ hp x (by simp) y (by simp))⟩
  have ecard : E.card ≤ (Fintype.card Q).choose 2 - max (Fintype.card Q - 5) (2 * Fintype.card Q - 15) := by
    change (Finset.univ.powersetCard 2 \ P).card ≤ _
    rw [Finset.card_sdiff_of_subset hP, Finset.card_powersetCard, Finset.card_univ]
    omega
  let S := Finset.univ.image (fun q => M.evalFrom q v)
  by_cases hone : S.card ≤ 1
  · exact ⟨v, OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.sync_of_one M hone, by omega⟩
  have htwo : S.card = 2 := by
    change S.card ≤ 2 at hv
    omega
  obtain ⟨x,y,hxy,hS⟩ := Finset.card_eq_two.mp htwo
  obtain ⟨t, heq, ht⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.pair_bound M hs a E covers x y
  refine ⟨v ++ t, ⟨M.evalFrom x t, ?_⟩, ?_⟩
  · intro q
    have hq : M.evalFrom q v ∈ S := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    rw [hS] at hq
    rw [DFA.evalFrom_of_append]
    rcases Finset.mem_insert.mp hq with hx | hy
    · rw [hx]
    · rw [Finset.mem_singleton.mp hy]; exact heq.symm
  · rw [List.length_append]; omega

theorem finish_three {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (a : α)
    (ha : (Finset.univ.image (fun q => M.step q a)).card ≤ 5) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 3) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (2 * u.length + Fintype.card Q - 2) +
        ((Fintype.card Q).choose 2 - max (Fintype.card Q - 5) (2 * Fintype.card Q - 15)) + 1 := by
  by_cases low : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 2
  · obtain ⟨w,hw,hl⟩ := finish_two M hs hn a ha u low
    exact ⟨w,hw,by omega⟩
  obtain ⟨v,hv,hl⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.pin_image_compression M hs u (by omega)
  obtain ⟨w,hw,h⟩ := finish_two M hs hn a ha v (by omega)
  exact ⟨w,hw,by omega⟩

def H1 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 7 ≤ Fintype.card Q →
    Fintype.card Q ≤ 8 → M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (¬ ∃ (b : α) (x y z : Q), ∀ q, M.step q b = x ∨ M.step q b = y ∨ M.step q b = z) →
    ∀ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ 5 →
    ¬ (∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2 -
        max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1 ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (u : List α) (P : Finset (Finset Q)) (d : ℕ),
      (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧ P ⊆ Finset.univ.powersetCard 2 ∧
      (∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2-P.card) + d ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (e : Fin 5 → Q) (g : Q → Fin 5) (p : List α), Function.Surjective g ∧
      (∀ q, M.step q a = e (g q)) ∧ (∀ i, M.evalFrom (e i) p = e (i+1)) ∧
      1+12*p.length+4*(Fintype.card Q-5+2) ≤ (Fintype.card Q-1)^2) →
    (∀ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 4 →
      (Fintype.card Q-1)^2 < 7*v.length + 6*Fintype.card Q - 14) →
    (∀ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 3 →
      (Fintype.card Q-1)^2 < (2*v.length+Fintype.card Q-2) +
        ((Fintype.card Q).choose 2 - max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2

def H2 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 9 ≤ Fintype.card Q →
    Fintype.card Q ≤ 10 → M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (¬ ∃ (b : α) (x y z : Q), ∀ q, M.step q b = x ∨ M.step q b = y ∨ M.step q b = z) →
    ∀ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ 5 →
    ¬ (∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2 -
        max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1 ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (u : List α) (P : Finset (Finset Q)) (d : ℕ),
      (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧ P ⊆ Finset.univ.powersetCard 2 ∧
      (∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2-P.card) + d ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (e : Fin 5 → Q) (g : Q → Fin 5) (p : List α), Function.Surjective g ∧
      (∀ q, M.step q a = e (g q)) ∧ (∀ i, M.evalFrom (e i) p = e (i+1)) ∧
      1+12*p.length+4*(Fintype.card Q-5+2) ≤ (Fintype.card Q-1)^2) →
    (∀ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 4 →
      (Fintype.card Q-1)^2 < 7*v.length + 6*Fintype.card Q - 14) →
    (∀ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 3 →
      (Fintype.card Q-1)^2 < (2*v.length+Fintype.card Q-2) +
        ((Fintype.card Q).choose 2 - max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.H1 := by
  intro small large α Q inst dec M hn h12 hs reach hard norank3 a ha simple pool cyclic
  by_cases big : 11 ≤ Fintype.card Q
  · have hv : (univ.image (fun q => M.evalFrom q [a])).card ≤ 5 := ha
    obtain ⟨w,hw,hl⟩ := five_word_cost M hs (by omega) [a] hv
    refine ⟨w,hw,hl.trans ?_⟩
    simp only [List.length_singleton]
    have sizes : Fintype.card Q = 11 ∨ Fintype.card Q = 12 := by omega
    rcases sizes with e | e <;> rw [e] <;> decide
  by_contra bad
  have no4 (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 4) :
      (Fintype.card Q-1)^2 < 7*v.length + 6*Fintype.card Q - 14 := by
    obtain ⟨w,hw,hl⟩ := four_word_cost M hs (by omega) v hv
    exact Nat.lt_of_not_ge (fun h => bad ⟨w,hw,hl.trans h⟩)
  have no3 (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 3) :
      (Fintype.card Q-1)^2 < (2*v.length+Fintype.card Q-2) +
        ((Fintype.card Q).choose 2 - max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1 := by
    obtain ⟨w,hw,hl⟩ := finish_three M hs (by omega) a ha v hv
    exact Nat.lt_of_not_ge (fun h => bad ⟨w,hw,hl.trans h⟩)
  apply bad
  by_cases h : Fintype.card Q ≤ 8
  · exact small M hn h hs reach hard norank3 a ha simple pool cyclic no4 no3
  · exact large M (by omega) (by omega) hs reach hard norank3 a ha simple pool cyclic no4 no3

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H1_R1
