import OMAStatements.S_oeis_a165542
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic.Push
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- Credit: @namgnal

namespace A165542
open List

def top (M : Nat) (l : List Nat) : Prop := ∀ a ∈ l, a < M
def good (l : List Nat) : Prop :=
  ∀ a b c : Nat, [a,b,c] <+ l → a < b → ¬ (b < c ∨ c < a)
def dec (l : List Nat) : Prop := l.Pairwise (fun a b => b < a)
def below (X Y : List Nat) : Prop := ∀ a ∈ X, ∀ b ∈ Y, a < b

theorem good_of_sublist {l l' : List Nat} (h : l <+ l') (hg : good l') : good l :=
  fun a b c hsub hab => hg a b c (hsub.trans h) hab

theorem split_marker {M : Nat} {A B X Y : List Nat}
    (hX : M ∉ X) (hY : M ∉ Y)
    (hs : A ++ M :: B <+ X ++ M :: Y) : A <+ X ∧ B <+ Y := by
  induction X generalizing A with
  | nil =>
    simp only [nil_append] at hs
    rcases sublist_cons_iff.mp hs with h | ⟨R, he, hR⟩
    · exact False.elim (hY (h.subset (by simp)))
    · cases A with
      | nil =>
        simp only [nil_append, cons.injEq, true_and] at he
        subst R
        exact ⟨Sublist.refl [],hR⟩
      | cons a A =>
        simp only [cons_append, cons.injEq] at he
        have hh : M ∈ R := by rw [← he.2]; simp
        exact False.elim (hY (hR.subset hh))
  | cons x X ih =>
    have hX' : M ∉ X := by simpa using fun hm : M ∈ X => hX (mem_cons_of_mem _ hm)
    have hx : M ≠ x := by
      intro he
      exact hX (he ▸ mem_cons_self)
    simp only [cons_append] at hs
    rcases sublist_cons_iff.mp hs with h | ⟨R, he, hR⟩
    · obtain ⟨hA,hB⟩ := ih hX' h
      exact ⟨hA.cons _,hB⟩
    · cases A with
      | nil =>
        simp only [nil_append, cons.injEq] at he
        exact False.elim (hx he.1)
      | cons a A =>
        simp only [cons_append, cons.injEq] at he
        obtain ⟨ha, rfl⟩ := he
        obtain ⟨hA,hB⟩ := ih hX' hR
        exact ⟨ha ▸ hA.cons_cons _,hB⟩

theorem marker_deleted {M : Nat} {U X Y : List Nat}
    (hX : M ∉ X) (hY : M ∉ Y) (hU : M ∉ U)
    (hs : U <+ X ++ M :: Y) : U <+ X ++ Y := by
  let p : Nat → Bool := fun a => decide (a ≠ M)
  have hf (l : List Nat) (hn : M ∉ l) : l.filter p = l := by
    apply filter_eq_self.mpr
    intro a ha
    simp only [p, decide_eq_true_eq]
    intro he
    exact hn (he ▸ ha)
  have h := hs.filter p
  rw [hf U hU, filter_append, hf X hX] at h
  rw [filter_cons_of_neg (by simp [p]), hf Y hY] at h
  exact h
 
theorem insertion_criterion {M : Nat} {X Y : List Nat}
    (hX : top M X) (hY : top M Y) (hN : (X ++ Y).Nodup) :
    good (X ++ M :: Y) ↔ good (X ++ Y) ∧ dec X ∧ below X Y := by
  have hMX : M ∉ X := fun hm => Nat.lt_irrefl M (hX M hm)
  have hMY : M ∉ Y := fun hm => Nat.lt_irrefl M (hY M hm)
  constructor
  · intro hg
    refine ⟨good_of_sublist (Sublist.append (Sublist.refl X) ((Sublist.refl Y).cons M)) hg, ?_, ?_⟩
    · apply pairwise_of_forall_sublist
      intro a b hab
      have haX : a ∈ X := hab.subset (by simp)
      have hbX : b ∈ X := hab.subset (by simp)
      have hne : a ≠ b := by
        have hd : [a,b].Nodup := hN.sublist (sublist_append_of_sublist_left hab)
        simpa [Nodup, pairwise_cons] using hd
      have h3 : [a,b,M] <+ X ++ M :: Y :=
        Sublist.append hab (singleton_sublist.mpr mem_cons_self)
      have hh := hg a b M h3
      have hb := hX b hbX
      omega
    · intro a ha b hb
      have hne : a ≠ b := by
        have hsub : [a,b] <+ X ++ Y :=
          (singleton_sublist.mpr ha).append (singleton_sublist.mpr hb)
        have hd : [a,b].Nodup := hN.sublist hsub
        simpa [Nodup, pairwise_cons] using hd
      have h3 : [a,M,b] <+ X ++ M :: Y :=
        (singleton_sublist.mpr ha).append ((singleton_sublist.mpr hb).cons_cons M)
      have hh := hg a M b h3 (hX a ha)
      omega
  · rintro ⟨hG,hD,hB⟩ a b c habc hab hbad
    by_cases ha : a = M
    · subst a
      have hm : b ∈ X ++ M :: Y := habc.subset (by simp)
      rcases mem_append.mp hm with hm | hm
      · exact Nat.not_lt_of_ge (Nat.le_of_lt (hX b hm)) hab
      · rcases mem_cons.mp hm with h | h
        · omega
        · exact Nat.not_lt_of_ge (Nat.le_of_lt (hY b h)) hab
    by_cases hb : b = M
    · subst b
      change [a] ++ M :: [c] <+ X ++ M :: Y at habc
      obtain ⟨haa,hcc⟩ := split_marker hMX hMY habc
      have h := hB a (singleton_sublist.mp haa) c (singleton_sublist.mp hcc)
      have h' := hY c (singleton_sublist.mp hcc)
      omega
    by_cases hc : c = M
    · subst c
      change [a,b] ++ M :: [] <+ X ++ M :: Y at habc
      have hd := hD.forall_sublist (split_marker hMX hMY habc).1
      omega
    · have hU : M ∉ [a,b,c] := by simp [Ne.symm ha, Ne.symm hb, Ne.symm hc]
      exact hG a b c (marker_deleted hMX hMY hU habc) hab hbad


theorem dec_good {Y : List Nat} (hY : dec Y) : good Y := by
  intro a b c habc hab _
  have hsub : [a,b] <+ [a,b,c] := sublist_append_left [a,b] [c]
  have h := hY.forall_sublist (hsub.trans habc)
  omega

theorem dec_blocks_good {X Y : List Nat} (hX : dec X) (hY : dec Y)
    (hXY : below X Y) : good (X ++ Y) := by
  intro a b c habc hab hbad
  obtain ⟨A,B,he,hA,hB⟩ := sublist_append_iff.mp habc
  cases A with
  | nil =>
    simp only [nil_append] at he
    exact dec_good hY a b c (he ▸ hB) hab hbad
  | cons x A =>
    simp only [cons_append, cons.injEq] at he
    obtain ⟨rfl,he⟩ := he
    cases A with
    | nil =>
      simp only [nil_append] at he
      have hbc : [b,c] <+ Y := he ▸ hB
      have hca := hXY a (singleton_sublist.mp hA) c (hbc.subset (by simp))
      have hcb := hY.forall_sublist hbc
      omega
    | cons y A =>
      simp only [cons_append, cons.injEq] at he
      obtain ⟨rfl,_⟩ := he
      have hsub : [a,b] <+ a :: b :: A := sublist_append_left [a,b] A
      have h := hX.forall_sublist (hsub.trans hA)
      omega

theorem dec_right_if_nonempty_left {X Y : List Nat}
    (hN : Y.Nodup) (hX : X ≠ []) (hg : good (X ++ Y)) (hb : below X Y) :
    dec Y := by
  apply pairwise_of_forall_sublist
  intro b c hbc
  have hne : b ≠ c := by
    have h := hN.sublist hbc
    simpa [Nodup,pairwise_cons] using h
  obtain ⟨a,ha⟩ : ∃ a, a ∈ X := by
    cases X with
    | nil => contradiction
    | cons a X => exact ⟨a, mem_cons_self⟩
  have ha' := hb a ha b (hbc.subset (by simp))
  have hsub : [a,b,c] <+ X ++ Y := (singleton_sublist.mpr ha).append hbc
  have h := hg a b c hsub ha'
  omega

theorem exact_extension_criterion {M : Nat} {X Y : List Nat}
    (hX : top M X) (hY : top M Y) (hN : (X ++ Y).Nodup) :
    good (X ++ M :: Y) ↔ good Y ∧ dec X ∧ below X Y ∧ (X ≠ [] → dec Y) := by
  rw [insertion_criterion hX hY hN]
  constructor
  · rintro ⟨hg,hD,hB⟩
    refine ⟨good_of_sublist (sublist_append_right ..) hg,hD,hB,?_⟩
    intro hnon
    exact dec_right_if_nonempty_left (hN.sublist (sublist_append_right ..)) hnon hg hB
  · rintro ⟨hg,hD,hB,hcond⟩
    refine ⟨?_,hD,hB⟩
    by_cases hen : X=[]
    · simpa [hen] using hg
    · exact dec_blocks_good hD (hcond hen) hB


def shape (w : List Nat) : Prop :=
  dec w ∨ ∃ P L H, w = P ++ L ++ H ∧ dec P ∧ dec L ∧ dec H ∧
    L ≠ [] ∧ H ≠ [] ∧ below (L ++ H) P ∧ below L H

theorem good_shape (w : List Nat) (hN : w.Nodup) (hg : good w) : shape w := by
  by_cases hw0 : w = []
  · subst w
    exact Or.inl Pairwise.nil
  have hm := max_mem hw0
  obtain ⟨X,Y,hw,hMX⟩ := eq_append_cons_of_mem hm
  let M := w.max hw0
  change w = X ++ M :: Y at hw
  change M ∉ X at hMX
  have hNY : (M :: Y).Nodup := hN.sublist (hw ▸ sublist_append_right ..)
  have hMY : M ∉ Y := (nodup_cons.mp hNY).1
  have hltX : top M X := by
    intro a ha
    have hmem : a ∈ w := by rw [hw]; exact mem_append_left _ ha
    have hle : a ≤ M := le_max_of_mem hmem
    have hne : a ≠ M := fun he => hMX (he ▸ ha)
    omega
  have hltY : top M Y := by
    intro a ha
    have hmem : a ∈ w := by rw [hw]; exact mem_append_right _ (mem_cons_of_mem M ha)
    have hle : a ≤ M := le_max_of_mem hmem
    have hne : a ≠ M := fun he => hMY (he ▸ ha)
    omega
  have hNXY : (X ++ Y).Nodup :=
    hN.sublist (hw ▸ (Sublist.refl X).append ((Sublist.refl Y).cons M))
  have hx := (exact_extension_criterion hltX hltY hNXY).mp (hw ▸ hg)
  by_cases hX0 : X = []
  · subst X
    have hlen : Y.length < w.length := by simp [hw]
    rcases good_shape Y (nodup_cons.mp hNY).2 hx.1 with hdec | ⟨P,L,H,he,hP,hL,hH,hL0,hH0,hPLH,hLH⟩
    · left
      rw [hw]
      exact pairwise_cons.mpr ⟨hltY,hdec⟩
    · right
      refine ⟨M :: P,L,H,?_,pairwise_cons.mpr ⟨?_,hP⟩,hL,hH,hL0,hH0,?_,hLH⟩
      · simp [hw,he]
      · intro a ha
        exact hltY a (he ▸ mem_append_left _ (mem_append_left _ ha))
      · intro a ha b hb
        rcases mem_cons.mp hb with h | h
        · subst b
          exact hltY a (by simpa [he, append_assoc] using mem_append_right P ha)
        · exact hPLH a ha b h
  · right
    refine ⟨[],X,M :: Y,by simpa using hw,Pairwise.nil,hx.2.1,
      pairwise_cons.mpr ⟨hltY,hx.2.2.2 hX0⟩,hX0,by simp,by simp [below],?_⟩
    intro a ha b hb
    rcases mem_cons.mp hb with h | h
    · subst b
      exact hltX a ha
    · exact hx.2.2.1 a ha b h
termination_by w.length

theorem good_of_shape {w : List Nat} (hs : shape w) : good w := by
  rcases hs with hD | ⟨P,L,H,rfl,hP,hL,hH,_,_,hPLH,hLH⟩
  · exact dec_good hD
  · rw [append_assoc]
    intro a b c habc hab hbad
    obtain ⟨A,B,he,hA,hB⟩ := sublist_append_iff.mp habc
    cases A with
    | nil =>
      simp only [nil_append] at he
      exact dec_blocks_good hL hH hLH a b c (he ▸ hB) hab hbad
    | cons x A =>
      simp only [cons_append, cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      cases A with
      | nil =>
        simp only [nil_append] at he
        have hbc : [b,c] <+ L ++ H := he ▸ hB
        have h := hPLH b (hbc.subset (by simp)) a (singleton_sublist.mp hA)
        omega
      | cons y A =>
        simp only [cons_append, cons.injEq] at he
        obtain ⟨rfl,_⟩ := he
        have hsub : [a,b] <+ a :: b :: A := sublist_append_left [a,b] A
        have h := hP.forall_sublist (hsub.trans hA)
        omega

theorem good_iff_shape (w : List Nat) (hN : w.Nodup) : good w ↔ shape w :=
  ⟨good_shape w hN,good_of_shape⟩

def avoids (l : List Nat) : Prop :=
  ∀ m a b c : Nat, [m,a,b,c] <+ l → a < m → b < m → c < m →
    a < b → ¬ (b < c ∨ c < a)

theorem avoids_of_sublist {l l' : List Nat} (h : l <+ l')
    (hg : avoids l') : avoids l :=
  fun m a b c hsub => hg m a b c (hsub.trans h)

theorem max_insert_avoids_iff {M : Nat} {X Y : List Nat}
    (hX : top M X) (hY : top M Y) :
    avoids (X ++ M :: Y) ↔ avoids (X ++ Y) ∧ good Y := by
  have hMX : M ∉ X := fun hm => Nat.lt_irrefl M (hX M hm)
  have hMY : M ∉ Y := fun hm => Nat.lt_irrefl M (hY M hm)
  constructor
  · intro ha
    refine ⟨avoids_of_sublist ((Sublist.refl X).append ((Sublist.refl Y).cons M)) ha,?_⟩
    intro a b c hh hab
    exact ha M a b c (sublist_append_of_sublist_right (hh.cons_cons M))
      (hY a (hh.subset (by simp))) (hY b (hh.subset (by simp))) (hY c (hh.subset (by simp))) hab
  · rintro ⟨ha,hg⟩ m a b c hs ham hbm hcm hab hbad
    by_cases hm : m = M
    · subst m
      change [] ++ M :: [a,b,c] <+ X ++ M :: Y at hs
      have hTail := (split_marker hMX hMY hs).2
      exact hg a b c hTail hab hbad
    · have hm' : m ≤ M := by
        have hh : m ∈ X ++ M :: Y := hs.subset (by simp)
        rcases mem_append.mp hh with hh | hh
        · exact Nat.le_of_lt (hX m hh)
        · rcases mem_cons.mp hh with he | he
          · omega
          · exact Nat.le_of_lt (hY m he)
      have han : a ≠ M := by omega
      have hbn : b ≠ M := by omega
      have hcn : c ≠ M := by omega
      have h4 : M ∉ [m,a,b,c] := by simp [Ne.symm hm, Ne.symm han, Ne.symm hbn, Ne.symm hcn]
      exact ha m a b c (marker_deleted hMX hMY h4 hs) ham hbm hcm hab hbad

def active (l s : List Nat) : Prop :=
  s <:+ l ∧ good s ∧ ∀ z, z <:+ l → good z → z.length ≤ s.length

theorem active_unique {l s t : List Nat} (hs : active l s) (ht : active l t) : s = t := by
  have hst := ht.2.2 s hs.1 hs.2.1
  have hts := hs.2.2 t ht.1 ht.2.1
  exact (suffix_of_suffix_length_le hs.1 ht.1 hst).eq_of_length (Nat.le_antisymm hst hts)

theorem active_after_insert {M : Nat} {P X Y W : List Nat}
    (h0 : active ((P ++ X) ++ Y) (X ++ Y))
    (hW : W <:+ X) (hgood : good (W ++ M :: Y))
    (hWmax : ∀ V, V <:+ X → good (V ++ M :: Y) → V.length ≤ W.length) :
    active ((P ++ X) ++ M :: Y) (W ++ M :: Y) := by
  refine ⟨suffix_append_self_iff.mpr (hW.trans ⟨P,rfl⟩),hgood,?_⟩
  intro Z hZ hG
  by_cases hshort : Z.length ≤ Y.length
  · simp; omega
  have hm : M :: Y <:+ (P ++ X) ++ M :: Y := ⟨P ++ X,rfl⟩
  have hmz : M :: Y <:+ Z := suffix_of_suffix_length_le hm hZ (by simp; omega)
  obtain ⟨V,he⟩ := hmz
  subst Z
  have hVp : V <:+ P ++ X := suffix_append_self_iff.mp hZ
  have hVY : V ++ Y <:+ (P ++ X) ++ Y := suffix_append_self_iff.mpr hVp
  have hVdel : V ++ Y <+ V ++ M :: Y := (Sublist.refl V).append ((Sublist.refl Y).cons M)
  have hvold := h0.2.2 (V ++ Y) hVY (good_of_sublist hVdel hG)
  have hVlen : V.length ≤ X.length := by simp only [length_append] at hvold; omega
  have hVx : V <:+ X := suffix_of_suffix_length_le hVp ⟨P,rfl⟩ hVlen
  have hb := hWmax V hVx hG
  simp; omega

theorem no_extension_if_nondec {M : Nat} {X Y : List Nat}
    (hX : top M X) (hY : top M Y) (hN : (X ++ Y).Nodup) (hdec : ¬ dec Y) :
    ∀ V, V <:+ X → good (V ++ M :: Y) → V = [] := by
  intro V hV hG
  have hNV : (V ++ Y).Nodup := hN.sublist (hV.sublist.append (Sublist.refl Y))
  have hXV : top M V := fun a ha => hX a (hV.subset ha)
  have h := ((exact_extension_criterion hXV hY hNV).mp hG).2.2.2
  by_cases hnon : V = []
  · exact hnon
  · exact False.elim (hdec (h hnon))

theorem no_extension_if_bad_last {M a b : Nat} {X Y : List Nat}
    (hX : top M (X ++ [a])) (hY : top M Y) (hN : ((X ++ [a]) ++ Y).Nodup)
    (hb : b ∈ Y) (hbad : b ≤ a) :
    ∀ V, V <:+ X ++ [a] → good (V ++ M :: Y) → V = [] := by
  intro V hV hG
  by_cases hnon : V=[]
  · exact hnon
  exfalso
  have hNV : (V ++ Y).Nodup := hN.sublist (hV.sublist.append (Sublist.refl Y))
  have hXV : top M V := fun a ha => hX a (hV.subset ha)
  have hL : [a] <:+ V := suffix_of_suffix_length_le ⟨X,rfl⟩ hV (by
    cases V <;> simp_all)
  have ha : a ∈ V := hL.subset (by simp)
  have hBl := ((exact_extension_criterion hXV hY hNV).mp hG).2.2.1 a ha b hb
  omega

theorem optimal_low_extension {M : Nat} {P L H : List Nat}
    (hP : top M (P ++ L)) (hH : top M H) (hN : ((P ++ L) ++ H).Nodup)
    (hHigh : below H P) (hH0 : H ≠ []) :
    ∀ V, V <:+ P ++ L → good (V ++ M :: H) → V.length ≤ L.length := by
  intro V hV hG
  by_cases hnot : V.length ≤ L.length
  · exact hnot
  exfalso
  have hNV : (V ++ H).Nodup := hN.sublist (hV.sublist.append (Sublist.refl H))
  have hXV : top M V := fun a ha => hP a (hV.subset ha)
  have hd : L <:+ V := suffix_of_suffix_length_le ⟨P,rfl⟩ hV (by omega)
  obtain ⟨Z,he⟩ := hd
  subst V
  have hZ : Z <:+ P := suffix_append_self_iff.mp hV
  have hZ0 : Z ≠ [] := by
    intro hz
    simp [hz] at hnot
  obtain ⟨a,ha⟩ : ∃ a, a ∈ Z := by
    cases Z with
    | nil => contradiction
    | cons a Z => exact ⟨a,mem_cons_self⟩
  obtain ⟨b,hb⟩ : ∃ b, b ∈ H := by
    cases H with
    | nil => contradiction
    | cons b H => exact ⟨b,mem_cons_self⟩
  have h1 := hHigh b hb a (hZ.subset ha)
  have h2 := ((exact_extension_criterion hXV hH hNV).mp hG).2.2.1 a (mem_append_left _ ha) b hb
  omega

theorem active_exists (w : List Nat) : ∃ s, active w s := by
  classical
  induction w with
  | nil =>
    have he : good [] := dec_good Pairwise.nil
    exact ⟨[],⟨[],rfl⟩,he,fun z hz _ => hz.length_le⟩
  | cons a w ih =>
    by_cases hg : good (a :: w)
    · exact ⟨a::w,⟨[],rfl⟩,hg,fun z hz _ => hz.length_le⟩
    obtain ⟨S,hS⟩ := ih
    have hw : w <:+ a :: w := ⟨[a],rfl⟩
    refine ⟨S,hS.1.trans hw,hS.2.1,?_⟩
    intro z hz hG
    have hl := hz.length_le
    have hneq : z.length ≠ (a::w).length := by
      intro he
      exact hg (hz.eq_of_length he ▸ hG)
    have hz' : z <:+ w := suffix_of_suffix_length_le hz hw (by simpa using show z.length ≤ w.length from by simp at hl hneq; omega)
    exact hS.2.2 z hz' hG

theorem legal_cut_by_active_length {M : Nat} {X Y S : List Nat}
    (hM1 : top M X) (hM2 : top M Y) (hOld : avoids (X++Y)) (hS : active (X++Y) S) :
    avoids (X++M::Y) ↔ Y.length ≤ S.length := by
  rw [max_insert_avoids_iff hM1 hM2]
  refine ⟨fun h => hS.2.2 Y ⟨X,rfl⟩ h.2,?_⟩
  intro hlen
  exact ⟨hOld,good_of_sublist (suffix_of_suffix_length_le ⟨X,rfl⟩ hS.1 hlen).sublist hS.2.1⟩

theorem good_prepend_max {M : Nat} {Y : List Nat} (hM : top M Y) (hN : Y.Nodup) (hgood : good Y) :
    good (M :: Y) := by
  have h := exact_extension_criterion (X:=[]) (M:=M) (Y:=Y) (by simp [top]) hM (by simpa using hN)
  exact h.mpr ⟨hgood,Pairwise.nil,by simp [below],by simp⟩

theorem active_nondecreasing_right {M : Nat} {P X Y : List Nat}
    (h0 : active ((P ++ X) ++ Y) (X ++ Y))
    (hX : top M X) (hY : top M Y) (hN : (X ++ Y).Nodup) (hdec : ¬ dec Y) :
    active ((P ++ X) ++ M :: Y) (M :: Y) := by
  apply active_after_insert (W:=[]) h0 ⟨X,by simp⟩
  · exact good_prepend_max hY (hN.sublist (sublist_append_right ..)) (good_of_sublist (sublist_append_right ..) h0.2.1)
  · intro V hV hVg
    simp [no_extension_if_nondec hX hY hN hdec V hV hVg]

theorem active_last_bad {M a b : Nat} {P X Y : List Nat}
    (h0 : active ((P ++ (X++[a])) ++ Y) ((X++[a]) ++ Y))
    (hX : top M (X++[a])) (hY : top M Y) (hN : ((X++[a]) ++ Y).Nodup)
    (hb : b ∈ Y) (hbad : b ≤ a) :
    active ((P ++ (X++[a])) ++ M :: Y) (M :: Y) := by
  apply active_after_insert (W:=[]) h0 ⟨X++[a],by simp⟩
  · exact good_prepend_max hY (hN.sublist (sublist_append_right ..)) (good_of_sublist (sublist_append_right ..) h0.2.1)
  · intro V hV hVg
    simp [no_extension_if_bad_last hX hY hN hb hbad V hV hVg]

theorem active_critical_low_high {M : Nat} {P A L H : List Nat}
    (h0 : active ((P ++ (A++L)) ++ H) ((A++L) ++ H))
    (hM1 : top M (A++L)) (hM2 : top M H) (hN : ((A++L) ++ H).Nodup)
    (hL : dec L) (hD : dec H) (hH0 : H ≠ []) (hLH : below L H) (hHA : below H A) :
    active ((P ++ (A++L)) ++ M :: H) (L ++ M :: H) := by
  apply active_after_insert h0 ⟨A,rfl⟩
  · have hN' : (L++H).Nodup := hN.sublist ((sublist_append_right A L).append (Sublist.refl H))
    exact (exact_extension_criterion (fun a ha => hM1 a (mem_append_right _ ha)) hM2 hN').mpr
      ⟨dec_good hD,hL,hLH,fun _ => hD⟩
  · exact optimal_low_extension hM1 hM2 hN hHA hH0

def decActive (l s : List Nat) : Prop :=
  s <:+ l ∧ dec s ∧ ∀ z, z <:+ l → dec z → z.length ≤ s.length

theorem decActive_of_blocks {P L H : List Nat} (hL0 : L ≠ []) (hH0 : H ≠ [])
    (hH : dec H) (hLH : below L H) : decActive ((P++L)++H) H := by
  have h0 : H <:+ (P++L)++H := ⟨P++L,rfl⟩
  refine ⟨h0,hH,?_⟩
  intro z hz hd
  by_cases hlen : z.length ≤ H.length
  · exact hlen
  exfalso
  let a := L.getLast hL0
  have he : L.dropLast ++ [a] = L := dropLast_concat_getLast hL0
  have ha : a ∈ L := by rw [← he]; simp
  have hs : a :: H <:+ (P++L)++H := by
    refine ⟨P++L.dropLast,?_⟩
    rw [← he]; simp [append_assoc]
  have hhz : a :: H <:+ z := suffix_of_suffix_length_le hs hz (by simp; omega)
  obtain ⟨b,hb⟩ : ∃ b, b ∈ H := by
    cases H with
    | nil => contradiction
    | cons b H => exact ⟨b,mem_cons_self⟩
  have hab : [a,b] <+ a::H := (singleton_sublist.mpr hb).cons_cons a
  have h1 := hd.forall_sublist (hab.trans hhz.sublist)
  have h2 := hLH a ha b hb
  omega

theorem active_rightmost_cut {M : Nat} {P X W : List Nat}
    (hAct : active (P++X) X) (hM : top M X) (hN : X.Nodup) (hD : decActive X W) :
    active ((P++X) ++ [M]) (W ++ [M]) := by
  have hAct' : active ((P++X) ++ []) (X++[]) := by simpa using hAct
  apply active_after_insert (Y:=[]) hAct' hD.1
  · have hN' := hN.sublist hD.1.sublist
    have hE := exact_extension_criterion (M:=M) (X:=W) (Y:=[])
      (fun a ha => hM a (hD.1.subset ha)) (by simp [top]) (by simpa using hN')
    exact hE.mpr ⟨dec_good Pairwise.nil,hD.2.1,by simp [below],fun _ => Pairwise.nil⟩
  · intro V hV hG
    have hN' := hN.sublist hV.sublist
    have hE := exact_extension_criterion (M:=M) (X:=V) (Y:=[])
      (fun a ha => hM a (hV.subset ha)) (by simp [top]) (by simpa using hN')
    exact hD.2.2 V hV (hE.mp hG).2.1

def Blocks (P L H : List Nat) : Prop :=
  dec P ∧ dec L ∧ dec H ∧ L ≠ [] ∧ H ≠ [] ∧ below (L++H) P ∧ below L H

theorem block_not_dec {P L H : List Nat} (h : Blocks P L H) :
    ¬ dec ((P++L)++H) := by
  intro hd
  obtain ⟨a,ha⟩ : ∃ a, a ∈ L := by
    have h0 := h.2.2.2.1
    cases L with
    | nil => contradiction
    | cons a L => exact ⟨a,mem_cons_self⟩
  obtain ⟨b,hb⟩ : ∃ b, b ∈ H := by
    have h0 := h.2.2.2.2.1
    cases H with
    | nil => contradiction
    | cons b H => exact ⟨b,mem_cons_self⟩
  have hh : [a,b] <+ (P++L)++H :=
    (singleton_sublist.mpr (mem_append_right P ha)).append (singleton_sublist.mpr hb)
  have h1 := hd.forall_sublist hh
  have h2 := h.2.2.2.2.2.2 a ha b hb
  omega

theorem blocks_unique {P L H P' L' H' : List Nat}
    (h : Blocks P L H) (h' : Blocks P' L' H')
    (he : (P++L)++H = (P'++L')++H') : P=P' ∧ L=L' ∧ H=H' := by
  have hD := decActive_of_blocks (P:=P) h.2.2.2.1 h.2.2.2.2.1 h.2.2.1 h.2.2.2.2.2.2
  have hD' := decActive_of_blocks (P:=P') h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.1 h'.2.2.2.2.2.2
  rw [← he] at hD'
  have hle := hD'.2.2 H hD.1 hD.2.1
  have hge := hD.2.2 H' hD'.1 hD'.2.1
  have hh := (suffix_of_suffix_length_le hD.1 hD'.1 hle).eq_of_length (Nat.le_antisymm hle hge)
  subst H'
  have hp : P++L=P'++L' := List.append_cancel_right he
  obtain ⟨b,hb⟩ : ∃ b, b ∈ H := by
    have h0 := h.2.2.2.2.1
    cases H with
    | nil => contradiction
    | cons b H => exact ⟨b,mem_cons_self⟩
  let f : Nat → Bool := fun v => decide (v < b)
  have hFilt (A C : List Nat) (hA : below H A) (hC : below C H) :
      (A++C).filter f = C := by
    have hAf : A.filter f = [] := by
      rw [filter_eq_nil_iff]
      intro v hv
      simp only [f, decide_eq_true_eq]
      have h := hA b hb v hv
      omega
    have hCf : C.filter f = C := by
      rw [filter_eq_self]
      intro v hv
      exact decide_eq_true (hC v hv b hb)
    simp [filter_append,hAf,hCf]
  have hL : L=L' := by
    have hpp := congrArg (List.filter f) hp
    rw [hFilt P L (fun a ha => h.2.2.2.2.2.1 a (mem_append_right L ha)) h.2.2.2.2.2.2,
      hFilt P' L' (fun a ha => h'.2.2.2.2.2.1 a (mem_append_right L' ha)) h'.2.2.2.2.2.2] at hpp
    exact hpp
  subst L'
  exact ⟨List.append_cancel_right hp,rfl,rfl⟩

theorem membership_of_nonempty {l : List Nat} (h : l ≠ []) : ∃ a, a ∈ l := by
  cases l with
  | nil => contradiction
  | cons a l => exact ⟨a,mem_cons_self⟩

theorem blocks_prepend_high {M : Nat} {P L H : List Nat}
    (h : Blocks P L H) (hM : top M ((P++L)++H)) : Blocks (M::P) L H := by
  rcases h with ⟨hP,hL,hH,hL0,hH0,hPLH,hLH⟩
  refine ⟨pairwise_cons.mpr ⟨fun a ha => hM a (mem_append_left _ (mem_append_left _ ha)),hP⟩,
    hL,hH,hL0,hH0,?_,hLH⟩
  intro a ha b hb
  rcases mem_cons.mp hb with h | h
  · subst b
    exact hM a (by simpa [append_assoc] using mem_append_right P ha)
  · exact hPLH a ha b h

theorem new_high_blocks {M : Nat} {L H : List Nat}
    (hL : dec L) (hH : dec H) (hL0 : L ≠ []) (hLH : below L H)
    (hM1 : top M L) (hM2 : top M H) : Blocks [] L (M::H) := by
  refine ⟨Pairwise.nil,hL,pairwise_cons.mpr ⟨hM2,hH⟩,hL0,by simp,by simp [below],?_⟩
  intro a ha b hb
  rcases mem_cons.mp hb with h | h
  · subst b
    exact hM1 a ha
  · exact hLH a ha b h

theorem rightmost_block_label {M : Nat} {P X W : List Nat}
    (hAct : active (P++X) X) (hM : top M X) (hN : X.Nodup) (hD : decActive X W)
    (hW0 : W ≠ []) :
    active ((P++X) ++ [M]) (W ++ [M]) ∧ Blocks [] W [M] := by
  refine ⟨active_rightmost_cut hAct hM hN hD,?_⟩
  refine ⟨Pairwise.nil,hD.2.1,by simp [dec],hW0,by simp,by simp [below],?_⟩
  intro a ha m hm
  have hme : m = M := by simpa using hm
  subst m
  exact hM a (hD.1.subset ha)

theorem rightmost_dec_label {M : Nat} {P X : List Nat}
    (hAct : active (P++X) X) (hM : top M X) (hN : X.Nodup)
    (hDX : dec X) (hX0 : X ≠ []) :
    active ((P++X) ++ [M]) (X ++ [M]) ∧ Blocks [] X [M] :=
  rightmost_block_label hAct hM hN ⟨⟨[],rfl⟩,hDX,fun _ hz _ => hz.length_le⟩ hX0

theorem rightmost_three_block_label {M : Nat} {P A L H : List Nat}
    (hAct : active (P++((A++L)++H)) ((A++L)++H))
    (hM : top M ((A++L)++H)) (hN : ((A++L)++H).Nodup) (hB : Blocks A L H) :
    active ((P++((A++L)++H)) ++ [M]) (H ++ [M]) ∧ Blocks [] H [M] :=
  rightmost_block_label hAct hM hN
    (decActive_of_blocks hB.2.2.2.1 hB.2.2.2.2.1 hB.2.2.1 hB.2.2.2.2.2.2)
    hB.2.2.2.2.1

theorem critical_three_block_label {M : Nat} {P A L H : List Nat}
    (h0 : active ((P ++ (A++L)) ++ H) ((A++L) ++ H))
    (hM1 : top M (A++L)) (hM2 : top M H) (hN : ((A++L) ++ H).Nodup)
    (hB : Blocks A L H) :
    active ((P ++ (A++L)) ++ M :: H) (L ++ M :: H) ∧ Blocks [] L (M::H) := by
  rcases hB with ⟨hA,hL,hH,hL0,hH0,hALH,hLH⟩
  have hLHm : top M L := fun a ha => hM1 a (mem_append_right A ha)
  exact ⟨active_critical_low_high h0 hM1 hM2 hN hL hH hH0 hLH
     (fun a ha => hALH a (mem_append_right L ha)),
     new_high_blocks hL hH hL0 hLH hLHm hM2⟩

theorem nondec_three_block_label {M : Nat} {P X A L H : List Nat}
    (h0 : active ((P++X)++((A++L)++H)) (X++((A++L)++H)))
    (hX : top M X) (hY : top M ((A++L)++H)) (hN : (X++((A++L)++H)).Nodup)
    (hB : Blocks A L H) :
    active ((P++X)++M::((A++L)++H)) (M::((A++L)++H)) ∧ Blocks (M::A) L H :=
  ⟨active_nondecreasing_right h0 hX hY hN (block_not_dec hB),blocks_prepend_high hB hY⟩

theorem dec_cut_label {M : Nat} {P X Y : List Nat}
    (h0 : active ((P++X)++Y) (X++Y)) (hM1 : top M X) (hM2 : top M Y)
    (hN : (X++Y).Nodup) (hD : dec (X++Y)) (hY0 : Y ≠ []) :
    active ((P++X)++M::Y) (M::Y) ∧ dec (M::Y) := by
  have hD' := pairwise_append.mp hD
  refine ⟨?_,pairwise_cons.mpr ⟨hM2,hD'.2.1⟩⟩
  by_cases hx : X = []
  · subst X
    apply active_after_insert (W:=[]) h0 ⟨[],rfl⟩
    · exact dec_good (pairwise_cons.mpr ⟨hM2,hD'.2.1⟩)
    · intro V hV _
      simpa using hV.length_le
  · obtain ⟨b,hb⟩ := membership_of_nonempty hY0
    have hx' : ∃ Q a, X=Q++[a] := ⟨X.dropLast,X.getLast hx,(dropLast_concat_getLast hx).symm⟩
    obtain ⟨Q,a,rfl⟩ := hx'
    have hba := hD'.2.2 a (by simp) b hb
    exact active_last_bad h0 hM1 hM2 hN hb (Nat.le_of_lt hba)

theorem split_high_label {M : Nat} {P X A B : List Nat}
    (h0 : active ((P++(X++A))++B) ((X++A)++B)) (hM1 : top M (X++A))
    (hM2 : top M B) (hN : ((X++A)++B).Nodup) (hD : dec (A++B))
    (hA0 : A ≠ []) (hB0 : B ≠ []) :
    active ((P++(X++A))++M::B) (M::B) ∧ dec (M::B) := by
  have hD' := pairwise_append.mp hD
  refine ⟨?_,pairwise_cons.mpr ⟨hM2,hD'.2.1⟩⟩
  obtain ⟨b,hb⟩ := membership_of_nonempty hB0
  have ha' : ∃ Q a, A=Q++[a] := ⟨A.dropLast,A.getLast hA0,(dropLast_concat_getLast hA0).symm⟩
  obtain ⟨Q,a,rfl⟩ := ha'
  have hba := hD'.2.2 a (by simp) b hb
  have h0' : active ((P++((X++Q)++[a]))++B) (((X++Q)++[a])++B) := by simpa [append_assoc] using h0
  have h1 : top M ((X++Q)++[a]) := by simpa [append_assoc] using hM1
  have h2 : (((X++Q)++[a])++B).Nodup := by simpa [append_assoc] using hN
  simpa [append_assoc] using active_last_bad h0' h1 hM2 h2 hb (Nat.le_of_lt hba)

inductive Label where
  | down (l : Nat)
  | three (i j k : Nat)
deriving DecidableEq

def HasLabel (l : List Nat) : Label → Prop
  | .down n => dec l ∧ l.length=n
  | .three i j k => ∃ P L H, l = (P++L)++H ∧ Blocks P L H ∧
      P.length=i ∧ L.length=j ∧ H.length=k

def childD (l i : Nat) : Label :=
  if i=l then .three 0 l 1 else .down (l-i+1)

def childT (p l h i : Nat) : Label :=
  if i=p+l+h then .three 0 h 1
  else if i<p then .three (1+(p-i)) l h
  else if i<p+l then .three 1 (p+l-i) h
  else if i=p+l then .three 0 l (h+1)
  else .down (p+l+h-i+1)

def site (M i : Nat) (P S : List Nat) : List Nat :=
  (P ++ S.take i) ++ M :: S.drop i

theorem site_eq_of_split {M i : Nat} {P S A B : List Nat}
    (he : S=A++B) (hlen : A.length=i) : site M i P S = (P++A)++M::B := by
  simp [site,he,take_left' hlen,drop_left' hlen]

theorem has_down {l : List Nat} (hd : dec l) : HasLabel l (.down l.length) :=
  ⟨hd,rfl⟩

theorem has_three {P L H : List Nat} (hb : Blocks P L H) :
    HasLabel ((P++L)++H) (.three P.length L.length H.length) :=
  ⟨P,L,H,rfl,hb,rfl,rfl,rfl⟩

theorem all_dec_children {M i : Nat} {P S : List Nat}
    (ha : active (P++S) S) (hM : top M S) (hN : S.Nodup) (hd : dec S)
    (hS0 : S ≠ []) (hi : i≤S.length) :
    ∃ W, active (site M i P S) W ∧ HasLabel W (childD S.length i) := by
  by_cases hn : i=S.length
  · subst i
    rw [site_eq_of_split (S:=S) (A:=S) (B:=[]) (by simp) rfl]
    simp only [childD]
    obtain ⟨hact,hb⟩ := rightmost_dec_label ha hM hN hd hS0
    refine ⟨S++[M],hact,?_⟩
    simpa [append_assoc] using has_three hb
  · let A := S.take i
    let B := S.drop i
    have hs : S=A++B := (take_append_drop i S).symm
    have hL : A.length=i := by simp [A,Nat.min_eq_left hi]
    have hR : B.length=S.length-i := by simp [B]
    have hB0 : B ≠ [] := by
      intro he
      simp [he] at hR
      omega
    rw [site_eq_of_split hs hL]
    have hA : active ((P++A)++B) (A++B) := by simpa [append_assoc,← hs] using ha
    have hM1 : top M A := fun a he => hM a (by rw [hs]; exact mem_append_left _ he)
    have hM2 : top M B := fun a he => hM a (by rw [hs]; exact mem_append_right _ he)
    obtain ⟨hact,hdec⟩ := dec_cut_label hA hM1 hM2 (hs ▸ hN) (hs ▸ hd) hB0
    refine ⟨M::B,hact,?_⟩
    simpa [childD,hn,hR,Nat.add_comm] using has_down hdec

theorem blocks_trim_P {P L H P' : List Nat}
    (hb : Blocks P L H) (hp : P' <:+ P) : Blocks P' L H := by
  refine ⟨hb.1.sublist hp.sublist,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,?_,hb.2.2.2.2.2.2⟩
  intro a ha b hh
  exact hb.2.2.2.2.2.1 a ha b (hp.subset hh)

theorem blocks_trim_L_drop_P {P L H L' : List Nat}
    (hb : Blocks P L H) (hL' : L' <:+ L) (hL0 : L' ≠ []) : Blocks [] L' H := by
  refine ⟨Pairwise.nil,hb.2.1.sublist hL'.sublist,hb.2.2.1,hL0,hb.2.2.2.2.1,by simp [below],?_⟩
  intro a ha b hh
  exact hb.2.2.2.2.2.2 a (hL'.subset ha) b hh

theorem all_three_children {M i : Nat} {Q P L H : List Nat}
    (ha : active (Q++((P++L)++H)) ((P++L)++H))
    (hM : top M ((P++L)++H)) (hN : ((P++L)++H).Nodup) (hb : Blocks P L H)
    (hi : i≤P.length+L.length+H.length) :
    ∃ W, active (site M i Q ((P++L)++H)) W ∧
      HasLabel W (childT P.length L.length H.length i) := by
  let S := (P++L)++H
  have hS : S.length=P.length+L.length+H.length := by simp [S,Nat.add_assoc]
  change ∃ W, active (site M i Q S) W ∧ HasLabel W (childT P.length L.length H.length i)
  by_cases hend : i=P.length+L.length+H.length
  · rw [site_eq_of_split (A:=S) (B:=[]) (by simp) (hS.trans hend.symm)]
    obtain ⟨hact,hnew⟩ := rightmost_three_block_label ha hM hN hb
    refine ⟨H++[M],hact,?_⟩
    simpa [childT,hend,append_assoc] using has_three hnew
  by_cases hpr : i<P.length
  · let A := P.take i
    let B := P.drop i
    have hP : P=A++B := (take_append_drop i P).symm
    have hA : A.length=i := by simp [A,Nat.min_eq_left (Nat.le_of_lt hpr)]
    have hB : B.length=P.length-i := by simp [B]
    have hsp : S=A++((B++L)++H) := by simp [S,hP,append_assoc]
    rw [site_eq_of_split hsp hA]
    have ha' : active ((Q++A)++((B++L)++H)) (A++((B++L)++H)) :=
      by simpa [append_assoc,hP] using ha
    have hm1 : top M A := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_left _ hh)
    have hm2 : top M ((B++L)++H) := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_right _ hh)
    obtain ⟨hact,hnew⟩ := nondec_three_block_label ha' hm1 hm2 (hsp ▸ hN) (blocks_trim_P hb (drop_suffix ..))
    refine ⟨M::((B++L)++H),hact,?_⟩
    simpa [childT,hend,hpr,hB,append_assoc,Nat.add_comm] using has_three hnew
  by_cases hl : i<P.length+L.length
  · let j := i-P.length
    have hj : j < L.length := by dsimp [j]; omega
    let A := L.take j
    let B := L.drop j
    have hL : L=A++B := (take_append_drop j L).symm
    have hA : (P++A).length=i := by simp [A,j,Nat.min_eq_left (Nat.le_of_lt hj)]; omega
    have hB : B.length=P.length+L.length-i := by simp [B,j]; omega
    have hB0 : B ≠ [] := by
      intro he
      simp [he] at hB
      omega
    have hsp : S=(P++A)++(([]++B)++H) := by simp [S,hL,append_assoc]
    rw [site_eq_of_split hsp hA]
    have ha' : active ((Q++(P++A))++(([]++B)++H)) ((P++A)++(([]++B)++H)) :=
      by simpa [append_assoc,hL] using ha
    have hm1 : top M (P++A) := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_left _ hh)
    have hm2 : top M (([]++B)++H) := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_right _ hh)
    obtain ⟨hact,hnew⟩ := nondec_three_block_label ha' hm1 hm2 (hsp ▸ hN)
      (blocks_trim_L_drop_P hb (drop_suffix ..) hB0)
    refine ⟨M::(([]++B)++H),hact,?_⟩
    simpa [childT,hend,hpr,hl,hB,append_assoc,Nat.add_comm] using has_three hnew
  by_cases hcrit : i=P.length+L.length
  · have hs : S=(P++L)++H := rfl
    have hlen : (P++L).length=i := by simp [hcrit]
    rw [site_eq_of_split hs hlen]
    have ha' : active ((Q++(P++L))++H) ((P++L)++H) := by simpa [append_assoc] using ha
    have hm1 : top M (P++L) := fun a hh => hM a (mem_append_left H hh)
    have hm2 : top M H := fun a hh => hM a (mem_append_right (P++L) hh)
    obtain ⟨hact,hnew⟩ := critical_three_block_label ha' hm1 hm2 hN hb
    refine ⟨L++M::H,hact,?_⟩
    simp only [childT,if_neg hend,if_neg hpr,if_neg hl,if_pos hcrit]
    simpa [Nat.add_comm] using has_three hnew
  · let j := i-(P.length+L.length)
    have hjp : 0<j := by dsimp [j]; omega
    have hj : j<H.length := by dsimp [j]; omega
    let A := H.take j
    let B := H.drop j
    have hH : H=A++B := (take_append_drop j H).symm
    have hA : ((P++L)++A).length=i := by simp [A,j,Nat.min_eq_left (Nat.le_of_lt hj)]; omega
    have hB : B.length=P.length+L.length+H.length-i := by simp [B,j]; omega
    have hA0 : A ≠ [] := by
      intro he
      have hlen : A.length=j := by simp [A,Nat.min_eq_left (Nat.le_of_lt hj)]
      simp [he] at hlen; omega
    have hB0 : B ≠ [] := by
      intro he
      simp [he] at hB
      omega
    have hsp : S=((P++L)++A)++B := by simp [S,hH,append_assoc]
    rw [site_eq_of_split hsp hA]
    have ha' : active ((Q++((P++L)++A))++B) (((P++L)++A)++B) :=
      by simpa [append_assoc,hH] using ha
    have hm1 : top M ((P++L)++A) := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_left _ hh)
    have hm2 : top M B := fun a hh => hM a (by change a ∈ S; rw [hsp]; exact mem_append_right _ hh)
    obtain ⟨hact,hnew⟩ := split_high_label ha' hm1 hm2 (hsp ▸ hN) (hH ▸ hb.2.2.1) hA0 hB0
    refine ⟨M::B,hact,?_⟩
    simpa [childT,hend,hpr,hl,hcrit,hB,Nat.add_comm] using has_down hnew

theorem hasLabel_exists {w : List Nat} (hn : w.Nodup) (hg : good w) :
    ∃ v, HasLabel w v := by
  rcases good_shape w hn hg with hD | ⟨P,L,H,rfl,hP,hL,hH,hL0,hH0,hPLH,hLH⟩
  · exact ⟨.down w.length,has_down hD⟩
  · exact ⟨.three P.length L.length H.length,has_three ⟨hP,hL,hH,hL0,hH0,hPLH,hLH⟩⟩
 
theorem hasLabel_unique {w : List Nat} {v v' : Label} (ha : HasLabel w v)
    (hb : HasLabel w v') : v=v' := by
  cases v with
  | down n =>
    cases v' with
    | down k => exact congrArg Label.down (ha.2.symm.trans hb.2)
    | three i j k =>
      obtain ⟨P,L,H,rfl,h,_,_,_⟩ := hb
      exact False.elim (block_not_dec h ha.1)
  | three i j k =>
    cases v' with
    | down n =>
      obtain ⟨P,L,H,rfl,h,_,_,_⟩ := ha
      exact False.elim (block_not_dec h hb.1)
    | three i' j' k' =>
      obtain ⟨P,L,H,hw,h,hPi,hLj,hHk⟩ := ha
      obtain ⟨P',L',H',hw',h',hPi',hLj',hHk'⟩ := hb
      obtain ⟨rfl,rfl,rfl⟩ := blocks_unique h h' (hw.symm.trans hw')
      simp [← hPi,← hLj,← hHk,← hPi',← hLj',← hHk']

theorem marked_split_unique {M : Nat} {A B C D : List Nat}
    (hA : M∉A) (hB : M∉B) (hC : M∉C) (hD : M∉D)
    (he : A++M::B=C++M::D) : A=C ∧ B=D := by
  have h1 : A++M::B <+ C++M::D := he ▸ Sublist.refl _
  have h2 : C++M::D <+ A++M::B := he ▸ Sublist.refl _
  obtain ⟨h1a,h1b⟩ := split_marker hC hD h1
  obtain ⟨h2a,h2b⟩ := split_marker hA hB h2
  exact ⟨h1a.eq_of_length (Nat.le_antisymm h1a.length_le h2a.length_le),
    h1b.eq_of_length (Nat.le_antisymm h1b.length_le h2b.length_le)⟩
 
def wordInv (n : Nat) (w : List Nat) : Prop :=
  w.Nodup ∧ (∀ a, a ∈ w ↔ a < n) ∧ avoids w

theorem max_rank_parent (n : Nat) (w : List Nat) :
    wordInv (n+1) w ↔ ∃ A B, w=A++n::B ∧ wordInv n (A++B) ∧ good B := by
  constructor
  · rintro ⟨hnd,hm,hav⟩
    have hn : n ∈ w := (hm n).2 (Nat.lt_succ_self n)
    obtain ⟨A,B,rfl,hA⟩ := eq_append_cons_of_mem hn
    have hB : n ∉ B := (nodup_cons.mp (hnd.sublist (sublist_append_right ..))).1
    have hsub : A++B <+ A++n::B := (Sublist.refl A).append ((Sublist.refl B).cons n)
    have htop : top n (A++B) := by
      intro a ha
      have h := (hm a).1 (hsub.subset ha)
      have han : a ≠ n := by
        intro he
        subst a
        exact (mem_append.mp ha).elim hA hB
      omega
    have hsplit := (max_insert_avoids_iff
        (fun a ha => htop a (mem_append_left _ ha))
        (fun b hb => htop b (mem_append_right _ hb))).mp hav
    refine ⟨A,B,rfl,⟨hnd.sublist hsub,?_,hsplit.1⟩,hsplit.2⟩
    intro a
    refine ⟨htop a,?_⟩
    intro hh
    have ha := (hm a).2 (Nat.lt_trans hh (Nat.lt_succ_self n))
    rcases mem_append.mp ha with ha | hb
    · exact mem_append_left _ ha
    · rcases mem_cons.mp hb with hh' | hb
      · omega
      · exact mem_append_right _ hb
  · rintro ⟨A,B,rfl,⟨hnd,hm,ha⟩,hgood⟩
    have htA : top n A := fun a hh => (hm a).1 (mem_append_left _ hh)
    have htB : top n B := fun a hh => (hm a).1 (mem_append_right _ hh)
    have hnB : n ∉ B := fun hh => Nat.lt_irrefl _ (htB n hh)
    have hnd' := nodup_append.mp hnd
    refine ⟨nodup_append.mpr ⟨hnd'.1,nodup_cons.mpr ⟨hnB,hnd'.2.1⟩,?_⟩,
      ?_,(max_insert_avoids_iff htA htB).mpr ⟨ha,hgood⟩⟩
    · intro a hA b hB
      rcases mem_cons.mp hB with hb | hb
      · subst b
        exact Nat.ne_of_lt (htA a hA)
      · exact hnd'.2.2 a hA b hb
    · intro a
      constructor
      · intro hm
        rcases mem_append.mp hm with hh | hh
        · exact Nat.lt_trans (htA a hh) (Nat.lt_succ_self n)
        · rcases mem_cons.mp hh with h | h
          · omega
          · exact Nat.lt_trans (htB a h) (Nat.lt_succ_self n)
      · intro hh
        by_cases he : a=n
        · subst a
          exact mem_append_cons_self
        have hlt : a<n := by omega
        rcases mem_append.mp ((hm a).2 hlt) with ha' | hb'
        · exact mem_append_left _ ha'
        · exact mem_append_right _ (mem_cons_of_mem n hb')

theorem max_rank_parent_unique (n : Nat) {w A B A' B' : List Nat}
    (he : w=A++n::B) (he' : w=A'++n::B')
    (h : wordInv n (A++B)) (h' : wordInv n (A'++B')) : A=A' ∧ B=B' := by
  have hN := fun hh => Nat.lt_irrefl n ((h.2.1 n).1 hh)
  have hN' := fun hh => Nat.lt_irrefl n ((h'.2.1 n).1 hh)
  exact marked_split_unique (fun ha => hN (mem_append_left _ ha))
    (fun hb => hN (mem_append_right _ hb)) (fun ha => hN' (mem_append_left _ ha))
    (fun hb => hN' (mem_append_right _ hb)) (he.symm.trans he')

theorem four_sublist_ofFn {n : Nat} {f : Fin n → Nat} {a b c d : Nat} :
    [a,b,c,d] <+ List.ofFn f ↔
      ∃ i j k l : Fin n, i<j ∧ j<k ∧ k<l ∧ f i=a ∧ f j=b ∧ f k=c ∧ f l=d := by
  let w := List.ofFn f
  have nW : w.length=n := length_ofFn
  let cast : Fin w.length → Fin n := Fin.cast nW
  have hget (i : Fin w.length) : w[i] = f (cast i) := by simp [w,cast,List.getElem_ofFn,Fin.cast]
  change [a,b,c,d] <+ w ↔ _
  constructor
  · intro hh
    obtain ⟨indices,hh,hInc⟩ := sublist_eq_map_getElem hh
    rcases indices with ⟨⟩ | ⟨i, ⟨⟩ | ⟨j, ⟨⟩ | ⟨k, ⟨⟩ | ⟨l, ⟨⟩ | ⟨e,es⟩⟩⟩⟩⟩
    all_goals try simp [hget] at hh
    simp [pairwise_cons] at hInc
    refine ⟨cast i,cast j,cast k,cast l,hInc.1.1,hInc.2.1.1,hInc.2.2,?_,?_,?_,?_⟩
    · exact hh.1.symm
    · exact hh.2.1.symm
    · exact hh.2.2.1.symm
    · exact hh.2.2.2.symm
  · rintro ⟨i,j,k,l,hij,hjk,hkl,rfl,rfl,rfl,rfl⟩
    let ic := Fin.cast nW.symm i
    let jc := Fin.cast nW.symm j
    let kc := Fin.cast nW.symm k
    let lc := Fin.cast nW.symm l
    have hie : ic < jc := hij
    have hje : jc < kc := hjk
    have hke : kc < lc := hkl
    have hik : ic < kc := Nat.lt_trans hie hje
    have hjl : jc < lc := Nat.lt_trans hje hke
    have hil : ic < lc := Nat.lt_trans hik hke
    have hs : [ic,jc,kc,lc].Pairwise (fun a b => a < b) := by
      simp [pairwise_cons,hie,hje,hke,hik,hjl,hil]
    simpa only [map_cons,map_nil,hget,cast,ic,jc,kc,lc,Fin.cast_cast,Fin.cast_refl,id]
      using map_getElem_sublist hs

def idxAvoid {n : Nat} (f : Fin n → Fin n) : Prop :=
  ∀ i j k l : Fin n, i<j → j<k → k<l →
    f j<f i → f k<f i → f l<f i → f j<f k → ¬ (f k<f l ∨ f l<f j)

theorem idxAvoid_iff {n : Nat} (f : Fin n → Fin n) :
    idxAvoid f ↔ avoids (List.ofFn (fun i => (f i).val)) := by
  constructor
  · intro h m a b c hs ham hbm hcm hab
    obtain ⟨i,j,k,l,hi,hj,hk,rfl,rfl,rfl,rfl⟩ := four_sublist_ofFn.mp hs
    exact h i j k l hi hj hk ham hbm hcm hab
  · intro h i j k l hij hjk hkl ham hbm hcm hab
    apply h _ _ _ _ (four_sublist_ofFn.mpr ⟨i,j,k,l,hij,hjk,hkl,rfl,rfl,rfl,rfl⟩)
      ham hbm hcm hab

theorem rank_list_normalization {n : Nat} (f : Fin n → Fin n)
    (hI : ∀ i j, f i=f j → i=j) (hSurj : ∀ y, ∃ x, f x=y) :
    idxAvoid f ↔ wordInv n (List.ofFn (fun i => (f i).val)) := by
  have hN : (List.ofFn (fun i => (f i).val)).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    simp only [List.getElem_ofFn] at he
    have h := congrArg Fin.val (hI _ _ (Fin.ext he))
    simp only at h
    omega
  have hM (a : Nat) : a ∈ List.ofFn (fun i => (f i).val) ↔ a<n := by
    rw [mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩; exact (f i).isLt
    · intro ha
      obtain ⟨i,hi⟩ := hSurj ⟨a,ha⟩
      exact ⟨i,congrArg Fin.val hi⟩
  exact ⟨fun hh => ⟨hN,hM,(idxAvoid_iff f).mp hh⟩,fun hh => (idxAvoid_iff f).mpr hh.2.2⟩

theorem word_length {n : Nat} {w : List Nat} (h : wordInv n w) : w.length=n := by
  have hperm : w ~ List.range n :=
    (List.perm_ext_iff_of_nodup h.1 List.nodup_range).mpr (by
      intro a
      rw [List.mem_range]
      exact h.2.1 a)
  simpa using hperm.length_eq

def rankFn {n : Nat} {w : List Nat} (h : wordInv n w) (i : Fin n) : Fin n :=
  let ii : i.val < w.length := word_length h ▸ i.isLt
  ⟨w[i.val]'ii, (h.2.1 _).mp (List.mem_of_getElem (i:=i.val) (h:=ii) rfl)⟩

theorem rankFn_word {n : Nat} {w : List Nat} (h : wordInv n w) :
    List.ofFn (fun i => (rankFn h i).val) = w := by
  apply List.ext_getElem
  · simp [word_length h]
  · intro i h1 h2
    simp [List.getElem_ofFn,rankFn]

theorem rankFn_injective {n : Nat} {w : List Nat} (h : wordInv n w) :
    ∀ i j, rankFn h i=rankFn h j → i=j := by
  intro i j he
  have hI := congrArg Fin.val he
  simp [rankFn] at hI
  have h1 : i.val < w.length := word_length h ▸ i.isLt
  have h2 : j.val < w.length := word_length h ▸ j.isLt
  have hP := (List.pairwise_iff_getElem.mp h.1)
  apply Fin.ext
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun hj => hP j.val i.val h2 h1 hj hI.symm)
  · exact Nat.le_of_not_gt (fun hi => hP i.val j.val h1 h2 hi hI)

theorem rankFn_surjective {n : Nat} {w : List Nat} (h : wordInv n w) :
    ∀ y, ∃ x, rankFn h x=y := by
  intro y
  have hy := (h.2.1 y.val).mpr y.isLt
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hy
  let fi : Fin n := ⟨i,word_length h ▸ hi⟩
  refine ⟨fi,?_⟩
  apply Fin.ext
  simpa [rankFn,fi] using he

theorem rankFn_avoids {n : Nat} {w : List Nat} (h : wordInv n w) :
    idxAvoid (rankFn h) := by
  apply (idxAvoid_iff (rankFn h)).mpr
  rw [rankFn_word]
  exact h.2.2

theorem rank_list_injective {n : Nat} {f g : Fin n → Fin n}
    (he : List.ofFn (fun i => (f i).val) = List.ofFn (fun i => (g i).val)) : f=g := by
  funext i
  apply Fin.ext
  have h := congrArg (fun w : List Nat => w[i.val]?) he
  simpa [List.getElem?_ofFn,i.isLt] using h

def goodB (l : List Nat) : Bool :=
  l.all (fun a => l.all (fun b => l.all (fun c =>
    !(List.isSublist [a,b,c] l && decide (a < b) && decide (b < c ∨ c < a)))))

theorem goodB_spec (w : List Nat) : goodB w = true ↔ good w := by
  have htest (a b c : Nat) :
      (List.isSublist [a,b,c] w && decide (a < b) && decide (b < c ∨ c < a)) = true
        ↔ ([a,b,c] <+ w ∧ a < b) ∧ (b < c ∨ c < a) := by
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq,
      decide_eq_true_eq]
    exact and_congr (and_congr List.isSublist_iff_sublist Iff.rfl) Iff.rfl
  simp only [goodB, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro h a b c hs hab hc
    have hm : ∀ d ∈ [a,b,c], d ∈ w := fun _ hd => hs.subset hd
    exact h a (hm a (by simp)) b (hm b (by simp)) c (hm c (by simp))
      ((htest a b c).mpr ⟨⟨hs,hab⟩,hc⟩)
  · intro h a _ b _ c _ ht
    obtain ⟨⟨hs,hab⟩,hc⟩ := (htest a b c).mp ht
    exact h a b c hs hab hc

def insertion (n i : Nat) (w : List Nat) : List Nat := w.take i ++ n :: w.drop i
def legalIndices (w : List Nat) : List Nat :=
  (List.range (w.length+1)).filter (fun i => goodB (w.drop i))
def children (n : Nat) (w : List Nat) : List (List Nat) :=
  (legalIndices w).map (fun i => insertion n i w)

theorem legalIndices_spec {w : List Nat} {i : Nat} :
    i ∈ legalIndices w ↔ i ≤ w.length ∧ good (w.drop i) := by
  simp only [legalIndices, List.mem_filter, List.mem_range, goodB_spec]
  rw [Nat.lt_succ_iff]

def levels : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (levels n).flatMap (children n)

theorem mem_levels (n : Nat) (w : List Nat) : w ∈ levels n ↔ wordInv n w := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro hw
      have he : w=[] := by simpa [levels] using hw
      subst w
      simp [wordInv, avoids]
    · intro hw
      have hlen := word_length hw
      exact by simpa [levels] using List.length_eq_zero_iff.mp hlen
  | succ n ih =>
    constructor
    · intro hw
      change w ∈ (levels n).flatMap (children n) at hw
      rcases List.mem_flatMap.mp hw with ⟨v, hv, hchild⟩
      rcases List.mem_map.mp hchild with ⟨i, hi, he⟩
      obtain ⟨hil, hg⟩ := legalIndices_spec.mp hi
      have hinv := (ih v).mp hv
      apply (max_rank_parent n w).mpr
      refine ⟨v.take i,v.drop i,he.symm,?_,hg⟩
      rwa [List.take_append_drop]
    · intro hw
      obtain ⟨A, B, he, hp, hg⟩ := (max_rank_parent n w).mp hw
      change w ∈ (levels n).flatMap (children n)
      apply List.mem_flatMap.mpr
      refine ⟨A++B,(ih _).mpr hp,List.mem_map.mpr ⟨A.length, ?_, ?_⟩⟩
      · apply legalIndices_spec.mpr
        rw [List.drop_left, List.length_append]
        exact ⟨by omega, hg⟩
      · simpa [insertion, List.take_left, List.drop_left] using he.symm

theorem insertion_eq_injective {n i i' : Nat} {v v' : List Nat}
    (hv : wordInv n v) (hv' : wordInv n v')
    (hi : i≤v.length) (hi' : i'≤v'.length)
    (he : insertion n i v=insertion n i' v') : v=v' ∧ i=i' := by
  obtain ⟨ha, hb⟩ := max_rank_parent_unique n (w:=insertion n i v) rfl he
    (by simpa only [List.take_append_drop] using hv)
    (by simpa only [List.take_append_drop] using hv')
  constructor
  · have h : v.take i ++ v.drop i = v'.take i' ++ v'.drop i' := by rw [ha,hb]
    simpa only [List.take_append_drop] using h
  · have h := congrArg List.length ha
    simpa only [List.length_take, Nat.min_eq_left hi, Nat.min_eq_left hi'] using h

theorem nodup_map_local {α β : Type} {f : α → β} {l : List α} (hd : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a=f b → a=b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hl (fun b hb c hc => hf b (by simp [hb]) c (by simp [hc]))⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact ha (hf a (by simp) b (by simp [hb]) he.symm ▸ hb)

theorem nodup_children {n : Nat} {w : List Nat} (h : wordInv n w) :
    (children n w).Nodup := by
  apply nodup_map_local (List.nodup_range.sublist (List.filter_sublist))
  intro i hi i' hi' he
  exact (insertion_eq_injective h h (legalIndices_spec.mp hi).1 (legalIndices_spec.mp hi').1 he).2

theorem children_parent_injective {n : Nat} {v v' w : List Nat} (hv : wordInv n v)
    (hv' : wordInv n v') (h : w ∈ children n v) (h' : w ∈ children n v') : v=v' := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  obtain ⟨i',hi',he'⟩ := List.mem_map.mp h'
  exact (insertion_eq_injective hv hv' (legalIndices_spec.mp hi).1
    (legalIndices_spec.mp hi').1 (he.trans he'.symm)).1

theorem nodup_flatMap_local {α β : Type} {f : α → List β} {l : List α}
    (hd : l.Nodup) (hch : ∀ a ∈ l, (f a).Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, ∀ c, c ∈ f a → c ∈ f b → a=b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hd
    apply List.nodup_append.mpr
    refine ⟨hch a (by simp),ih hl (fun b hb => hch b (by simp [hb]))
      (fun b hb c hc => hf b (by simp [hb]) c (by simp [hc])),?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨b,hb,hxb⟩ := List.mem_flatMap.mp hy
    exact ha (hf a (by simp) b (by simp [hb]) x hx hxb ▸ hb)

theorem nodup_levels (n : Nat) : (levels n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply nodup_flatMap_local ih (fun v hv => nodup_children ((mem_levels n v).mp hv))
    exact fun v hv v' hv' _ h h' =>
      children_parent_injective ((mem_levels n v).mp hv) ((mem_levels n v').mp hv') h h'

theorem good_drop_iff_of_active {P S : List Nat} (ha : active (P++S) S) (i : Nat) :
    good ((P++S).drop i) ↔ P.length ≤ i := by
  constructor
  · intro hg
    have h := ha.2.2 _ (List.drop_suffix _ _) hg
    rw [List.length_drop, List.length_append] at h
    omega
  · intro hi
    have he : i=P.length+(i-P.length) := by omega
    rw [he, ← List.drop_drop, List.drop_left]
    exact good_of_sublist (List.drop_suffix _ _).sublist ha.2.1

theorem legalIndices_eq {P S : List Nat} (ha : active (P++S) S) :
    legalIndices (P++S) = (List.range (S.length+1)).map (P.length+·) := by
  simp only [legalIndices, List.length_append]
  rw [Nat.add_assoc, List.range_add, List.filter_append]
  have h₁ : ((List.range P.length).filter (fun i => goodB ((P++S).drop i)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi hg
    have a := (good_drop_iff_of_active ha i).mp ((goodB_spec _).mp hg)
    have b := List.mem_range.mp hi
    omega
  have h₂ : (((List.range (S.length+1)).map (P.length+·)).filter
      (fun i => goodB ((P++S).drop i)))=(List.range (S.length+1)).map (P.length+·) := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact (goodB_spec _).mpr ((good_drop_iff_of_active ha _).mpr (by omega))
  rw [h₁,h₂,List.nil_append]

theorem insertion_at_site (M i : Nat) (P S : List Nat) :
    insertion M (P.length+i) (P++S) = site M i P S := by
  simp only [insertion, site, List.take_append, List.drop_append, Nat.add_sub_cancel_left]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.nil_append]

theorem children_at_sites {n : Nat} {P S : List Nat} (ha : active (P++S) S) :
    children n (P++S) = (List.range (S.length+1)).map (fun i => site n i P S) := by
  simp only [children, legalIndices_eq ha, List.map_map]
  exact List.map_congr_left fun i _ => insertion_at_site n i P S

noncomputable def getActive (w : List Nat) : List Nat := (active_exists w).choose
theorem getActive_spec (w : List Nat) : active w (getActive w) := (active_exists w).choose_spec

noncomputable def labelOf (w : List Nat) : Label :=
  by
    classical
    exact if h : ∃ l, HasLabel (getActive w) l then h.choose else .down 0

theorem labelOf_eq {w s : List Nat} {l : Label} (ha : active w s) (hl : HasLabel s l) :
    labelOf w=l := by
  have hs := active_unique (getActive_spec w) ha
  have he : ∃ l', HasLabel (getActive w) l' := ⟨l,hs.symm ▸ hl⟩
  unfold labelOf
  rw [dif_pos he]
  exact hasLabel_unique (hs ▸ he.choose_spec) hl

theorem active_nonempty {w s : List Nat} (h0 : w ≠ []) (h : active w s) : s ≠ [] := by
  have hgood : good [w.getLast h0] := dec_good (by simp [dec])
  have hsub : [w.getLast h0] <:+ w :=
    ⟨w.take (w.length - 1), List.take_append_getLast w h0⟩
  have hlen := h.2.2 _ hsub hgood
  intro hs
  simp [hs] at hlen

def labelChildren : Label → List Label
  | .down l => (List.range (l+1)).map (childD l)
  | .three p l h => (List.range (p+l+h+1)).map (childT p l h)

theorem label_children_eq {n : Nat} {w : List Nat} (hn : n≠0) (hw : wordInv n w) :
    (children n w).map labelOf = labelChildren (labelOf w) := by
  let S := getActive w
  have ha : active w S := getActive_spec w
  have hw0 : w ≠ [] := by
    intro hnil
    have h := word_length hw
    simp [hnil] at h
    omega
  have hS0 : S ≠ [] := active_nonempty hw0 ha
  have hN : S.Nodup := hw.1.sublist ha.1.sublist
  have htop : top n S := fun a hm => (hw.2.1 a).1 (ha.1.sublist.subset hm)
  obtain ⟨P,hP⟩ := ha.1
  have hwPS : w = P++S := hP.symm
  have ha' : active (P++S) S := hwPS ▸ ha
  rcases hasLabel_exists hN ha.2.1 with ⟨v,hv⟩
  rw [labelOf_eq ha hv, hwPS, children_at_sites ha', List.map_map]
  cases v with
  | down k =>
    obtain ⟨hd,hk⟩ := hv
    subst k
    apply List.map_congr_left
    intro i hi
    have hil : i≤S.length := by have h := List.mem_range.mp hi; omega
    obtain ⟨W,hW,hWl⟩ := all_dec_children ha' htop hN hd hS0 hil
    exact labelOf_eq hW hWl
  | three p l h =>
    obtain ⟨A,L,H,he,hb,hp,hl,hh⟩ := hv
    subst p; subst l; subst h
    have hlen : S.length=A.length+L.length+H.length := by rw [he]; simp [Nat.add_assoc]
    rw [labelChildren, ← hlen]
    apply List.map_congr_left
    intro i hi
    have hil : i≤A.length+L.length+H.length := by have h := List.mem_range.mp hi; omega
    rw [he] at ha' htop hN ⊢
    obtain ⟨W,hW,hWl⟩ := all_three_children ha' htop hN hb hil
    exact labelOf_eq hW hWl

theorem flatMap_congr_local {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ a ∈ xs, f a=g a) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

def labelLevels : Nat → List Label
  | 0 => [.down 1]
  | n+1 => (labelLevels n).flatMap labelChildren

theorem levels_labels_exact (n : Nat) :
    (levels (n+1)).map labelOf = labelLevels n := by
  induction n with
  | zero =>
    change (children 0 []).map labelOf = [.down 1]
    have h : labelOf [0] = .down 1 := by
      apply labelOf_eq (s:=[0])
      · refine ⟨⟨[],rfl⟩,dec_good (by simp [dec]),?_⟩
        intro z hz _
        exact hz.sublist.length_le
      · simp [HasLabel,dec]
    change [labelOf [0]]=[.down 1]
    rw [h]
  | succ n ih =>
    change ((levels (n+1)).flatMap (children (n+1))).map labelOf =
      (labelLevels n).flatMap labelChildren
    rw [List.map_flatMap, ← ih, List.flatMap_map]
    apply flatMap_congr_local
    intro w hw
    exact label_children_eq (by omega) ((mem_levels _ _).mp hw)

theorem levels_counts (n : Nat) : (levels (n+1)).length = (labelLevels n).length := by
  have h := congrArg List.length (levels_labels_exact n)
  simpa only [List.length_map] using h


def labelSize : Label → Nat
  | .down l => l
  | .three p l h => p+l+h

def labelOK : Label → Prop
  | .down l => 0<l
  | .three _ l h => 0<l ∧ 0<h

theorem child_down_size {l i : Nat} (hi : i≤l) :
    labelSize (childD l i) = if i=l then l+1 else l+1-i := by
  unfold childD
  split <;> simp only [labelSize] <;> omega

theorem child_three_size {p l h i : Nat} (hi : i≤p+l+h) :
    labelSize (childT p l h i) =
      if i=p+l+h then h+1 else if i=p+l then l+h+1 else p+l+h+1-i := by
  by_cases he : i=p+l+h
  · simp [childT,he,labelSize]
  simp only [childT,if_neg he]
  by_cases hp : i<p
  · simp only [if_pos hp,if_neg (by omega : i≠p+l),labelSize]
    omega
  simp only [if_neg hp]
  by_cases hl : i<p+l
  · simp only [if_pos hl,if_neg (by omega : i≠p+l),labelSize]
    omega
  simp only [if_neg hl]
  split <;> simp only [labelSize] <;> omega

def sizes (l : Nat) : List Nat := (List.range l).map (· + 2)

theorem sizes_nodup (l : Nat) : (sizes l).Nodup := by
  apply nodup_map_local List.nodup_range
  intro x _ y _ he
  omega

theorem mem_sizes {l m : Nat} : m∈sizes l ↔ 2 ≤ m ∧ m≤l+1 := by
  simp only [sizes,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨m-2,by omega,by omega⟩

theorem down_sizes_exact {l : Nat} (_h₀ : 0<l) :
    ((labelChildren (.down l)).map labelSize).Perm ((l+1)::sizes l) := by
  simp only [labelChildren,List.map_map]
  let S := List.range (l+1)
  let f : Nat→Nat := fun i => labelSize (childD l i)
  have hm : l∈S := List.mem_range.mpr (by omega)
  have hperm := (List.perm_cons_erase hm).map f
  change (S.map f).Perm _
  apply hperm.trans
  have hfl : f l=l+1 := by
    dsimp [f]
    rw [child_down_size (Nat.le_refl l),if_pos rfl]
  rw [List.map_cons,hfl]
  apply List.Perm.cons
  have hd : S.Nodup := List.nodup_range
  have hf (i : Nat) (hi : i∈S.erase l) : i<l ∧ f i=l+1-i := by
    obtain ⟨hn,hr⟩ := hd.mem_erase_iff.mp hi
    have hh := List.mem_range.mp hr
    exact ⟨by omega,by simp [f,child_down_size (by omega : i≤l),hn]⟩
  apply (List.perm_ext_iff_of_nodup
    (nodup_map_local (List.erase_sublist.nodup hd) (fun i hi j hj he => by
      obtain ⟨h₁,h₂⟩ := hf i hi
      obtain ⟨h₃,h₄⟩ := hf j hj
      rw [h₂,h₄] at he
      omega)) (sizes_nodup l)).mpr
  intro m
  rw [List.mem_map,mem_sizes]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨ha,hb⟩ := hf i hi
    omega
  · intro h
    let i := l+1-m
    have hi : i∈S.erase l := hd.mem_erase_iff.mpr
      ⟨by dsimp [i]; omega,List.mem_range.mpr (by dsimp [i]; omega)⟩
    exact ⟨i,hi,by rw [(hf i hi).2]; dsimp [i]; omega⟩

theorem three_sizes_exact {p l h : Nat} (_hl : 0<l) (hh : 0<h) :
    ((labelChildren (.three p l h)).map labelSize).Perm ((l+h+1)::sizes (p+l+h)) := by
  simp only [labelChildren,List.map_map]
  let L := p+l+h
  let S := List.range (L+1)
  let f : Nat→Nat := fun i => labelSize (childT p l h i)
  have hcr : p+l < L := by dsimp [L]; omega
  have hm : p+l∈S := List.mem_range.mpr (by omega)
  have hperm := (List.perm_cons_erase hm).map f
  change (S.map f).Perm _
  apply hperm.trans
  have hfc : f (p+l)=l+h+1 := by
    dsimp [f]
    rw [child_three_size (by omega : p+l≤p+l+h)]
    rw [if_neg (by omega : p+l≠p+l+h),if_pos rfl]
  rw [List.map_cons,hfc]
  apply List.Perm.cons
  have hd : S.Nodup := List.nodup_range
  let c : Nat→Nat := fun i => if i=L then p+l else i
  have hf (i : Nat) (hi : i∈S.erase (p+l)) : c i<L ∧ f i=L+1-c i := by
    obtain ⟨hn,hr⟩ := hd.mem_erase_iff.mp hi
    have hill : i≤L := by have h := List.mem_range.mp hr; omega
    have hi3 : i≤p+l+h := hill
    dsimp [f,c]
    rw [child_three_size hi3]
    by_cases he : i=L
    · rw [he]
      have ht : L=p+l+h := rfl
      simp only [if_pos ht]
      exact ⟨hcr,by dsimp [L]; omega⟩
    · have he' : i≠p+l+h := he
      simp only [if_neg he,if_neg he',if_neg hn]
      exact ⟨by omega,rfl⟩
  have hc (i j : Nat) (hi : i∈S.erase (p+l)) (hj : j∈S.erase (p+l))
      (e : c i=c j) : i=j := by
    have hi' := (hd.mem_erase_iff.mp hi).1
    have hj' := (hd.mem_erase_iff.mp hj).1
    dsimp [c] at e
    split at e <;> split at e <;> omega
  apply (List.perm_ext_iff_of_nodup
    (nodup_map_local (List.erase_sublist.nodup hd) (fun i hi j hj he => by
      apply hc i j hi hj
      obtain ⟨ha,he₁⟩ := hf i hi
      obtain ⟨hb,he₂⟩ := hf j hj
      omega)) (sizes_nodup L)).mpr
  intro m
  rw [List.mem_map,mem_sizes]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨ha,hb⟩ := hf i hi
    omega
  · rintro ⟨hml,hmh⟩
    let j := L+1-m
    have hj : j<L := by dsimp [j]; omega
    let i := if j=p+l then L else j
    have him : i∈S.erase (p+l) := by
      apply hd.mem_erase_iff.mpr
      dsimp [i]
      split <;> constructor
      · omega
      · exact List.mem_range.mpr (by omega)
      · assumption
      · exact List.mem_range.mpr (by omega)
    have hic : c i=j := by
      unfold c i
      split <;> simp_all
      omega
    exact ⟨i,him,by rw [(hf i him).2,hic]; dsimp [j]; omega⟩


def labelWeight (v : Label) : Nat := 2^(labelSize v)
def weightSum (l : List Label) : Nat := (l.map labelWeight).sum

theorem sizes_weight_sum (l : Nat) : ((sizes l).map (fun k ↦ 2^k)).sum + 4 = 4*2^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    have he0 : sizes (l+1)=sizes l++[l+2] := by
      unfold sizes
      rw [List.range_succ,List.map_append,List.map_singleton]
    rw [he0,List.map_append,List.map_singleton,List.sum_append_nat,
      List.sum_cons,List.sum_nil,Nat.add_zero,Nat.pow_succ (n:=2) (m:=l)]
    have hp : 2^(l+2)=4*2^l := by
      rw [Nat.pow_add]
      omega
    omega

theorem child_weight_bound {v : Label} (h : labelOK v) :
    weightSum (labelChildren v) ≤ 6*labelWeight v := by
  cases v with
  | down l =>
    have hperm := (down_sizes_exact h).map (fun k ↦ 2^k)
    have he := hperm.sum_nat
    simp only [List.map_map,Function.comp_def, List.map_cons, List.sum_cons] at he
    have hbase := sizes_weight_sum l
    change weightSum (labelChildren (.down l)) ≤ 6*2^l
    unfold weightSum labelWeight
    rw [he,Nat.pow_succ]
    omega
  | three p l h' =>
    obtain ⟨hl,hh⟩ := h
    have hperm := (three_sizes_exact (p:=p) hl hh).map (fun k ↦ 2^k)
    have he := hperm.sum_nat
    simp only [List.map_map,Function.comp_def, List.map_cons, List.sum_cons] at he
    have hbase := sizes_weight_sum (p+l+h')
    change weightSum (labelChildren (.three p l h')) ≤ 6*2^(p+l+h')
    unfold weightSum labelWeight
    rw [he]
    have hp : 2^(l+h'+1) ≤ 2^(p+l+h'+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at hp
    omega

theorem child_labelOK {v w : Label} (hv : labelOK v) (hw : w∈labelChildren v) :
    labelOK w := by
  cases v with
  | down l =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    change 0<l at hv
    unfold childD
    split <;> simp only [labelOK] <;> omega
  | three p l h =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hl,hh⟩ := hv
    by_cases he : i=p+l+h
    · simp [childT,he,labelOK,hh]
    simp only [childT,if_neg he]
    by_cases hp : i<p
    · simp [hp,labelOK,hl,hh]
    simp only [if_neg hp]
    by_cases hgap : i<p+l
    · simp only [if_pos hgap,labelOK]
      exact ⟨by omega,hh⟩
    simp only [if_neg hgap]
    split <;> simp only [labelOK] <;> omega

theorem labelLevels_OK (n : Nat) : ∀ l∈labelLevels n, labelOK l := by
  induction n with
  | zero =>
    intro l hl
    have he : l=.down 1 := by simpa [labelLevels] using hl
    subst l
    simp [labelOK]
  | succ n ih =>
    intro l hl
    rcases List.mem_flatMap.mp hl with ⟨v,hv,h⟩
    exact child_labelOK (ih v hv) h

theorem weightSum_flatMap_bound (l : List Label) (h : ∀ v∈l,labelOK v) :
    weightSum (l.flatMap labelChildren) ≤ 6*weightSum l := by
  induction l with
  | nil => decide
  | cons v l ih =>
    have hv := child_weight_bound (h v (by simp))
    have hl := ih (fun w hw ↦ h w (by simp [hw]))
    change weightSum (labelChildren v ++ l.flatMap labelChildren) ≤ 6*weightSum (v::l)
    simp only [weightSum,List.map_append,List.sum_append_nat,List.map_cons,List.sum_cons]
    unfold weightSum at hv hl
    omega

theorem weightSum_bound (n : Nat) :
    weightSum (labelLevels n) ≤ 2*6^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : weightSum (labelLevels (n+1)) ≤ 6*weightSum (labelLevels n) :=
      weightSum_flatMap_bound _ (labelLevels_OK _)
    rw [Nat.pow_succ]
    omega

theorem length_le_weightSum (l : List Label) : l.length≤weightSum l := by
  induction l with
  | nil => decide
  | cons v l ih =>
    have h : 1≤labelWeight v := Nat.one_le_pow _ _ (by decide)
    simp only [List.length_cons,weightSum,List.map_cons,List.sum_cons]
    unfold weightSum at ih
    omega

theorem levels_exponential_bound (n : Nat) :
    (levels (n+1)).length ≤ 2*6^n := by
  rw [levels_counts]
  exact Nat.le_trans (length_le_weightSum _) (weightSum_bound _)


end A165542



namespace A165542
open Filter
open scoped Topology

noncomputable def evalWord (W : Label→ℂ) (l : List Label) : ℂ := (l.map W).sum
def evBound (W : Label→ℂ) (C : ℝ) : Prop :=
  ∀ v, labelOK v → ‖W v‖ ≤ C * (labelWeight v:ℝ)

theorem evalWord_norm_le {W : Label→ℂ} {C : ℝ} {l : List Label}
    (hW : evBound W C) (hl : ∀ v∈l,labelOK v) :
    ‖evalWord W l‖ ≤ C * (weightSum l:ℝ) := by
  induction l with
  | nil => simp [evalWord,weightSum]
  | cons v l ih =>
    have hv := hW v (hl v (by simp))
    have hd := ih (fun w hw ↦ hl w (by simp [hw]))
    unfold evalWord weightSum at hd ⊢
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    calc
      ‖W v + (List.map W l).sum‖ ≤ ‖W v‖ + ‖(List.map W l).sum‖ := norm_add_le ..
      _ ≤ C*(labelWeight v:ℝ)+C*((l.map labelWeight).sum:ℝ) := add_le_add hv hd
      _ = _ := by ring

noncomputable def transferStat (W : Label→ℂ) (v : Label) : ℂ :=
  evalWord W (labelChildren v)

theorem transferStat_bound {W : Label→ℂ} {C : ℝ}
    (hC : 0≤C) (hW : evBound W C) : evBound (transferStat W) (6*C) := by
  intro v hv
  have hB := evalWord_norm_le hW (fun w hw ↦ child_labelOK hv hw)
  have hB' : (weightSum (labelChildren v):ℝ) ≤ 6*(labelWeight v:ℝ) := by
    exact_mod_cast child_weight_bound hv
  unfold transferStat
  calc
    ‖evalWord W (labelChildren v)‖ ≤ C*(weightSum (labelChildren v):ℝ) := hB
    _ ≤ C*(6*(labelWeight v:ℝ)) := mul_le_mul_of_nonneg_left hB' hC
    _ = _ := by ring

theorem evalWord_flatMap (W : Label→ℂ) (l : List Label) :
    evalWord W (l.flatMap labelChildren) = evalWord (transferStat W) l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have heq : (v::l).flatMap labelChildren=labelChildren v ++ l.flatMap labelChildren := rfl
    rw [heq]
    unfold evalWord at ih ⊢
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih,transferStat,evalWord]

noncomputable def evalSeries (t : ℂ) (W : Label→ℂ) : ℂ :=
  ∑' n, t^(n+1)*evalWord W (labelLevels n)

theorem summable_evalSeries {W : Label→ℂ} {C : ℝ} {t : ℂ}
    (hC : 0≤C) (hW : evBound W C) (ht : ‖t‖<1/6) :
    Summable (fun n ↦ t^(n+1)*evalWord W (labelLevels n)) := by
  have hg : 6*‖t‖<1 := by linarith
  have hs := (summable_geometric_of_lt_one (mul_nonneg (by norm_num : 0≤(6:ℝ)) (norm_nonneg t))
    hg).mul_left (2*C*‖t‖)
  apply hs.of_norm_bounded
  intro n
  have hB := evalWord_norm_le hW (labelLevels_OK n)
  have hS : (weightSum (labelLevels n):ℝ)≤2*6^n := by exact_mod_cast weightSum_bound n
  rw [norm_mul,norm_pow]
  calc
    ‖t‖^(n+1)*‖evalWord W (labelLevels n)‖ ≤ ‖t‖^(n+1)*(C*(weightSum (labelLevels n):ℝ)) :=
      mul_le_mul_of_nonneg_left hB (pow_nonneg (norm_nonneg _) _)
    _ ≤ ‖t‖^(n+1)*(C*(2*6^n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hC) (pow_nonneg (norm_nonneg _) _)
    _ = 2*C*‖t‖*(6*‖t‖)^n := by rw [pow_succ,mul_pow]; ring

theorem evalSeries_transfer {W : Label→ℂ} {C : ℝ} {t : ℂ}
    (hC : 0≤C) (hW : evBound W C) (ht : ‖t‖<1/6) :
    evalSeries t W=t*W (.down 1)+t*evalSeries t (transferStat W) := by
  have hs := (summable_evalSeries hC hW ht).sum_add_tsum_nat_add 1
  unfold evalSeries
  rw [← tsum_mul_left]
  rw [← hs]
  simp only [Finset.sum_range_one,zero_add,pow_one,labelLevels,evalWord,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  congr 1
  apply tsum_congr
  intro n
  change t^(n+1+1)*evalWord W ((labelLevels n).flatMap labelChildren) =
    t*(t^(n+1)*evalWord (transferStat W) (labelLevels n))
  rw [evalWord_flatMap,pow_succ]
  ring

end A165542



namespace A165542
open Filter
open scoped Topology BigOperators

noncomputable def dStat (y : ℂ) : Label→ℂ
  | .down l => y^l
  | .three _ _ _ => 0

noncomputable def hStat (x y z : ℂ) : Label→ℂ
  | .down _ => 0
  | .three p l h => x^p*y^l*z^h

noncomputable def prevHigh (y : ℂ) : Label→ℂ
  | .down _ => 0
  | .three _ _ h => y^(h-1)

theorem down_transfer_sum (W : Label→ℂ) (l : Nat) :
    transferStat W (.down l) = ∑ i∈Finset.range (l+1), W (childD l i) := by
  simp only [transferStat,evalWord,labelChildren,List.map_map]
  rfl

theorem three_transfer_sum (W : Label→ℂ) (p l h : Nat) :
    transferStat W (.three p l h) = ∑ i∈Finset.range (p+l+h+1), W (childT p l h i) := by
  simp only [transferStat,evalWord,labelChildren,List.map_map]
  rfl

theorem geom_range_reversed (y : ℂ) (l o : Nat) :
    (1-y)*(∑ i∈Finset.range l, y^(l-i+o)) = y^(o+1)-y^(l+o+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ']
    have he : (∑ i∈Finset.range l, y^(l+1-(i+1)+o)) =
        ∑ i∈Finset.range l, y^(l-i+o) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      omega
    change (1-y)*((∑ i∈Finset.range l, y^(l+1-(i+1)+o))+y^(l+1-0+o)) = _
    rw [he,mul_add,ih,Nat.sub_zero]
    have hL : l+1+o=l+o+1 := by omega
    rw [hL,Nat.add_assoc,pow_succ]
    ring

theorem finite_D_children (y : ℂ) (v : Label) (hv : labelOK v) :
    (1-y)*transferStat (dStat y) v =
      y^2*(dStat 1 v-dStat y v+hStat 1 1 1 v-prevHigh y v) := by
  cases v with
  | down l =>
    rw [down_transfer_sum,Finset.sum_range_succ]
    have hT : dStat y (childD l l)=0 := by simp [childD,dStat]
    have he : (∑ i∈Finset.range l, dStat y (childD l i)) =
        ∑ i∈Finset.range l, y^(l-i+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn := Finset.mem_range.mp hi
      simp [childD,dStat,ne_of_lt hn]
    rw [hT,add_zero,he,geom_range_reversed]
    simp only [dStat,hStat,prevHigh,one_pow,add_zero,sub_zero]
    rw [show l+1+1=l+2 by omega,pow_add]
    ring
  | three p l h =>
    obtain ⟨hl,hh⟩ := hv
    let L := p+l+h
    rw [three_transfer_sum,Finset.sum_range_succ]
    have hT : dStat y (childT p l h L)=0 := by simp [childT,dStat,L]
    rw [hT,add_zero]
    have he : L=(p+l+1)+(h-1) := by dsimp [L]; omega
    change (1-y)*(∑ i∈Finset.range L, dStat y (childT p l h i)) = _
    rw [he,Finset.sum_range_add]
    have hS₁ : (∑ i∈Finset.range (p+l+1), dStat y (childT p l h i))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hil := Finset.mem_range.mp hi
      have hnot : i≠p+l+h := by omega
      by_cases h₁ : i<p
      · simp [childT,dStat,hnot,h₁]
      by_cases h₂ : i<p+l
      · simp [childT,dStat,hnot,h₁,h₂]
      have h₃ : i=p+l := by omega
      simp only [childT,if_neg hnot,if_neg h₁,if_neg h₂,if_pos h₃,dStat]
    have hS₂ : (∑ i∈Finset.range (h-1), dStat y (childT p l h ((p+l+1)+i))) =
        ∑ i∈Finset.range (h-1), y^(h-1-i+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hil := Finset.mem_range.mp hi
      have e₁ : p+l+1+i≠p+l+h := by omega
      have e₂ : ¬p+l+1+i<p := by omega
      have e₃ : ¬p+l+1+i<p+l := by omega
      have e₄ : p+l+1+i≠p+l := by omega
      simp only [childT,dStat,if_neg e₁,if_neg e₂,if_neg e₃,if_neg e₄]
      congr 1
      omega
    rw [hS₁,zero_add,hS₂,geom_range_reversed]
    simp only [dStat,hStat,prevHigh,one_pow,mul_one,sub_self,zero_add]
    rw [show h-1+1+1=(h-1)+2 by omega,pow_add]
    ring

theorem finite_A_children (y z : ℂ) (v : Label) (hv : labelOK v) :
    transferStat (hStat 0 y z) v =
      z*(dStat y v+hStat 1 1 y v+hStat 1 y z v) := by
  cases v with
  | down l =>
    rw [down_transfer_sum,Finset.sum_range_succ]
    have hZ : (∑ i∈Finset.range l, hStat 0 y z (childD l i))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [childD,hStat,ne_of_lt (Finset.mem_range.mp hi)]
    rw [hZ]
    simp [childD,hStat,dStat,mul_comm]
  | three p l h =>
    obtain ⟨hl,hh⟩ := hv
    let L := p+l+h
    rw [three_transfer_sum,Finset.sum_range_succ]
    have he : hStat 0 y z (childT p l h L)=y^h*z := by simp [childT,hStat,L]
    rw [he]
    have hS : (∑ i∈Finset.range L, hStat 0 y z (childT p l h i))=y^l*z^(h+1) := by
      rw [Finset.sum_eq_single (p+l)]
      · have h₀ : p+l≠p+l+h := by omega
        simp only [childT,if_neg h₀,if_neg (by omega : ¬p+l<p),if_neg (Nat.lt_irrefl (p+l)),
          if_true,hStat,pow_zero,one_mul]
      · intro i hi hin
        have hi' := Finset.mem_range.mp hi
        have h₀ : i≠p+l+h := by omega
        by_cases hp : i<p
        · simp [childT,hStat,h₀,hp,zero_pow (by omega : 1+(p-i)≠0)]
        by_cases hq : i<p+l
        · simp [childT,hStat,h₀,hp,hq]
        simp [childT,hStat,h₀,hp,hq,hin]
      · intro hn
        exact False.elim (hn (Finset.mem_range.mpr (by dsimp [L]; omega)))
    rw [hS]
    simp only [dStat,hStat,one_pow,one_mul,zero_add,pow_succ]
    ring

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

noncomputable def hpStat (x y z : ℂ) : Label→ℂ
  | .down _ => 0
  | .three p l h => if p=0 then 0 else x^p*y^l*z^h

theorem hpStat_sub (x y z : ℂ) (v : Label) :
    hpStat x y z v=hStat x y z v-hStat 0 y z v := by
  cases v with
  | down => simp [hpStat,hStat]
  | three p l h =>
    by_cases hp : p=0
    · simp [hpStat,hStat,hp]
    · simp [hpStat,hStat,hp,zero_pow hp]

theorem finite_HP_children (x y z : ℂ) (v : Label) (hv : labelOK v) :
    (1-x)*(1-y)*transferStat (hpStat x y z) v =
      x^2*(1-y)*(hStat 1 y z v-hStat x y z v)+(1-x)*x*y*(hStat 1 1 z v-hStat 1 y z v) := by
  cases v with
  | down l =>
    rw [down_transfer_sum,Finset.sum_eq_zero]
    · simp [hStat]
    · intro i hi
      by_cases he : i=l <;> simp [childD,hpStat,he]
  | three p l h =>
    obtain ⟨hl,hh⟩ := hv
    rw [three_transfer_sum,Finset.sum_range_succ]
    have he : hpStat x y z (childT p l h (p+l+h))=0 := by simp [hpStat,childT]
    rw [he,add_zero,Finset.sum_range_add _ (p+l) h,Finset.sum_range_add _ p l]
    have h₁ : (∑ i∈Finset.range p, hpStat x y z (childT p l h i))=
       (∑ i∈Finset.range p, x^(p-i+1))*y^l*z^h := by
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hil := Finset.mem_range.mp hi
      have hne : i≠p+l+h := by omega
      have hp0 : 1+(p-i)≠0 := by omega
      simp only [childT,hpStat,if_neg hne,if_pos hil,if_neg hp0]
      rw [Nat.add_comm 1]
    have h₂ : (∑ i∈Finset.range l, hpStat x y z (childT p l h (p+i)))=
       x*(∑ i∈Finset.range l, y^(l-i))*z^h := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hil := Finset.mem_range.mp hi
      have hne : p+i≠p+l+h := by omega
      have h₀ : ¬p+i<p := by omega
      have h₁' : p+i<p+l := by omega
      simp only [childT,hpStat,if_neg hne,if_neg h₀,if_pos h₁',Nat.one_ne_zero,pow_one]
      have h₂' : p+l-(p+i)=l-i := by omega
      rw [h₂',if_false] 
    have h₃ : (∑ i∈Finset.range h, hpStat x y z (childT p l h (p+l+i)))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hil := Finset.mem_range.mp hi
      have hne : p+l+i≠p+l+h := by omega
      have h₀ : ¬p+l+i<p := by omega
      have h₁' : ¬p+l+i<p+l := by omega
      by_cases he : p+l+i=p+l
      · simp only [childT,if_neg hne,if_neg h₀,if_neg h₁',if_pos he,hpStat,if_true]
      · simp only [childT,if_neg hne,if_neg h₀,if_neg h₁',if_neg he,hpStat]
    rw [h₁,h₂,h₃,add_zero]
    have e₁ := geom_range_reversed x p 1
    have e₂ : (1-y)*(∑ i∈Finset.range l, y^(l-i))=y-y^(l+1) := by
      simpa using geom_range_reversed y l 0
    simp only [hStat,one_pow,one_mul]
    have e₃ : (1-x)*(∑ i∈Finset.range p, x^(p-i+1))=x^2-x^p*x^2 := by
      rw [e₁,show p+1+1=p+2 by omega,pow_add x p 2]
    rw [pow_succ] at e₂
    linear_combination ((1-y)*y^l*z^h)*e₃ + ((1-x)*x*z^h)*e₂

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

theorem evalWord_congr {W V : Label→ℂ} {l : List Label}
    (h : ∀ v∈l,W v=V v) : evalWord W l=evalWord V l :=
  congrArg List.sum (List.map_congr_left h)

theorem evalSeries_congr {t : ℂ} {W V : Label→ℂ}
    (h : ∀ v,labelOK v → W v=V v) : evalSeries t W=evalSeries t V := by
  unfold evalSeries
  apply tsum_congr
  intro n
  rw [evalWord_congr (fun v hv ↦ h v (labelLevels_OK n v hv))]

theorem evBound_add {W V : Label→ℂ} {C D : ℝ} (hW : evBound W C) (hV : evBound V D) :
    evBound (fun v ↦ W v+V v) (C+D) := by
  intro v hv
  exact (norm_add_le _ _).trans ((add_le_add (hW v hv) (hV v hv)).trans_eq (by ring))

theorem evBound_sub {W V : Label→ℂ} {C D : ℝ} (hW : evBound W C) (hV : evBound V D) :
    evBound (fun v ↦ W v-V v) (C+D) := by
  intro v hv
  exact (norm_sub_le _ _).trans ((add_le_add (hW v hv) (hV v hv)).trans_eq (by ring))

theorem evBound_scale {a : ℂ} {W : Label→ℂ} {C : ℝ} (hW : evBound W C) :
    evBound (fun v ↦ a*W v) (‖a‖*C) := by
  intro v hv
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hW v hv) (norm_nonneg a)

theorem evalWord_add (W V : Label→ℂ) (l : List Label) :
    evalWord (fun v ↦ W v+V v) l=evalWord W l+evalWord V l := by
  induction l with
  | nil => simp [evalWord]
  | cons v l ih =>
    simp only [evalWord,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem evalWord_sub (W V : Label→ℂ) (l : List Label) :
    evalWord (fun v ↦ W v-V v) l=evalWord W l-evalWord V l := by
  induction l with
  | nil => simp [evalWord]
  | cons v l ih =>
    simp only [evalWord,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem evalWord_scale (c : ℂ) (W : Label→ℂ) (l : List Label) :
    evalWord (fun v ↦ c*W v) l=c*evalWord W l := by
  induction l with
  | nil => simp [evalWord]
  | cons v l ih =>
    simp only [evalWord,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem evalSeries_add {t : ℂ} {W V : Label→ℂ}
    (hW : Summable (fun n ↦ t^(n+1)*evalWord W (labelLevels n)))
    (hV : Summable (fun n ↦ t^(n+1)*evalWord V (labelLevels n))) :
    evalSeries t (fun v ↦ W v+V v)=evalSeries t W+evalSeries t V := by
  unfold evalSeries
  rw [← hW.tsum_add hV]
  apply tsum_congr
  intro n
  rw [evalWord_add,mul_add]

theorem evalSeries_sub {t : ℂ} {W V : Label→ℂ}
    (hW : Summable (fun n ↦ t^(n+1)*evalWord W (labelLevels n)))
    (hV : Summable (fun n ↦ t^(n+1)*evalWord V (labelLevels n))) :
    evalSeries t (fun v ↦ W v-V v)=evalSeries t W-evalSeries t V := by
  unfold evalSeries
  rw [← hW.tsum_sub hV]
  apply tsum_congr
  intro n
  rw [evalWord_sub,mul_sub]

theorem evalSeries_scale (t c : ℂ) (W : Label→ℂ) :
    evalSeries t (fun v ↦ c*W v)=c*evalSeries t W := by
  unfold evalSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [evalWord_scale]
  ring

theorem dStat_bound {y : ℂ} (hy : ‖y‖≤2) : evBound (dStat y) 1 := by
  intro v hv
  cases v with
  | down l =>
    simp only [dStat,labelWeight,labelSize,norm_pow,Nat.cast_pow,Nat.cast_ofNat,one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hy _
  | three p l h => simp only [dStat,norm_zero,one_mul,Nat.cast_nonneg]

theorem hStat_bound {x y z : ℂ} (hx : ‖x‖≤2) (hy : ‖y‖≤2) (hz : ‖z‖≤2) :
    evBound (hStat x y z) 1 := by
  intro v hv
  cases v with
  | down l => simp only [hStat,norm_zero,one_mul,Nat.cast_nonneg]
  | three p l h =>
    simp only [hStat,labelWeight,labelSize,norm_mul,norm_pow,one_mul]
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_add]
    have hh (z : ℂ) (hz : ‖z‖≤2) (n : ℕ) : ‖z‖^n≤2^n :=
      pow_le_pow_left₀ (norm_nonneg _) hz _
    exact mul_le_mul (mul_le_mul (hh x hx p) (hh y hy l) (pow_nonneg (norm_nonneg _) _)
      (by positivity)) (hh z hz h) (pow_nonneg (norm_nonneg _) _) (by positivity)

theorem prevHigh_bound {y : ℂ} (hy : ‖y‖≤2) : evBound (prevHigh y) 1 := by
  intro v hv
  cases v with
  | down l => simp only [prevHigh,norm_zero,one_mul,Nat.cast_nonneg]
  | three p l h =>
    simp only [prevHigh,labelWeight,labelSize,norm_pow,Nat.cast_pow,Nat.cast_ofNat,one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hy _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

noncomputable def D (t y : ℂ) : ℂ := evalSeries t (dStat y)
noncomputable def H (t x y z : ℂ) : ℂ := evalSeries t (hStat x y z)
noncomputable def SPrev (t y : ℂ) : ℂ := evalSeries t (prevHigh y)

theorem H_prevHigh_eq (t y : ℂ) :
    H t 1 1 y=y*SPrev t y := by
  unfold H SPrev
  rw [← evalSeries_scale]
  apply evalSeries_congr
  intro v hv
  cases v with
  | down l => simp [hStat,prevHigh]
  | three p l h =>
    obtain ⟨_,hh⟩ := hv
    simp only [hStat,prevHigh,one_pow,one_mul]
    rw [← pow_succ',show h-1+1=h by omega]

theorem analytic_D_marker {t : ℂ} (ht : ‖t‖<1/6) :
    AnalyticOnNhd ℂ (D t) { y : ℂ | ‖y‖<2 } := by
  have hopen : IsOpen { y : ℂ | ‖y‖<2 } := isOpen_lt continuous_norm continuous_const
  apply (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr
  have ht' : 6*‖t‖<1 := by linarith
  have hS := (summable_geometric_of_lt_one
    (mul_nonneg (by norm_num : 0≤(6:ℝ)) (norm_nonneg t)) ht').mul_left (2*‖t‖)
  refine Complex.differentiableOn_tsum_of_summable_norm hS ?_ hopen ?_
  · intro n
    have hA (l : List Label) : Differentiable ℂ (fun y ↦ evalWord (dStat y) l) := by
      induction l with
      | nil => simp [evalWord,differentiable_const]
      | cons v l ih =>
        change Differentiable ℂ (fun y ↦ dStat y v+evalWord (dStat y) l)
        apply Differentiable.add _ ih
        cases v <;> simp [dStat,differentiable_const]
    have hD := hA (labelLevels n)
    exact (hD.const_mul (t^(n+1))).differentiableOn
  · intro n y hy
    have hN := evalWord_norm_le (dStat_bound (le_of_lt hy)) (labelLevels_OK n)
    have hW : (weightSum (labelLevels n):ℝ)≤2*6^n := by exact_mod_cast weightSum_bound n
    simp only [one_mul] at hN
    simp only [norm_mul,norm_pow]
    calc
      ‖t‖^(n+1)*‖evalWord (dStat y) (labelLevels n)‖ ≤ ‖t‖^(n+1)*(2*6^n) :=
        mul_le_mul_of_nonneg_left (hN.trans hW) (pow_nonneg (norm_nonneg _) _)
      _ = 2*‖t‖*(6*‖t‖)^n := by rw [pow_succ,mul_pow]; ring

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

noncomputable def F (t : ℂ) : ℂ := 1+D t 1+H t 1 1 1
noncomputable def Q (t y : ℂ) : ℂ := D t y+H t 1 1 y

theorem summable_eval_add {t : ℂ} {A B : Label→ℂ}
    (ha : Summable (fun n ↦ t^(n+1)*evalWord A (labelLevels n)))
    (hb : Summable (fun n ↦ t^(n+1)*evalWord B (labelLevels n))) :
    Summable (fun n ↦ t^(n+1)*evalWord (fun v ↦ A v+B v) (labelLevels n)) := by
  simpa only [evalWord_add,mul_add] using ha.add hb

theorem summable_eval_sub {t : ℂ} {A B : Label→ℂ}
    (ha : Summable (fun n ↦ t^(n+1)*evalWord A (labelLevels n)))
    (hb : Summable (fun n ↦ t^(n+1)*evalWord B (labelLevels n))) :
    Summable (fun n ↦ t^(n+1)*evalWord (fun v ↦ A v-B v) (labelLevels n)) := by
  simpa only [evalWord_sub,mul_sub] using ha.sub hb

theorem summable_eval_scale {t c : ℂ} {A : Label→ℂ}
    (ha : Summable (fun n ↦ t^(n+1)*evalWord A (labelLevels n))) :
    Summable (fun n ↦ t^(n+1)*evalWord (fun v ↦ c*A v) (labelLevels n)) := by
  refine (ha.mul_left c).congr ?_
  intro n
  rw [evalWord_scale]
  ring

theorem eval_transfer_equation {t m : ℂ} {W V : Label→ℂ} {C : ℝ}
    (ht : ‖t‖<1/6) (hC : 0≤C) (hW : evBound W C)
    (he : ∀ v,labelOK v → m*transferStat W v=V v) :
    m*evalSeries t W=m*t*W (.down 1)+t*evalSeries t V := by
  have h1 : m*evalSeries t (transferStat W)=evalSeries t V := by
    rw [← evalSeries_scale]
    exact evalSeries_congr he
  rw [evalSeries_transfer hC hW ht]
  linear_combination t*h1

theorem D_kernel_identity {t y : ℂ} (ht : ‖t‖<1/6) (hy : ‖y‖≤2) :
    (1-y+t*y^2)*D t y=t*y+t*y^2*(F t-2)-t*y*H t 1 1 y := by
  have he := eval_transfer_equation ht (by norm_num : (0:ℝ)≤1) (dStat_bound hy)
    (finite_D_children y)
  have hs {W : Label→ℂ} (hW : evBound W 1) :=
    summable_evalSeries (by norm_num : (0:ℝ)≤1) hW ht
  have hd1 := hs (dStat_bound (by norm_num : ‖(1:ℂ)‖≤2))
  have hdy := hs (dStat_bound hy)
  have hh0 : ‖(1:ℂ)‖≤2 := by norm_num
  have hh1 := hs (hStat_bound hh0 hh0 hh0)
  have hp := hs (prevHigh_bound hy)
  let W : Label→ℂ := fun v ↦ dStat 1 v-dStat y v+hStat 1 1 1 v-prevHigh y v
  have hW : evalSeries t W = D t 1-D t y+H t 1 1 1-SPrev t y := by
    unfold W D H SPrev
    rw [evalSeries_sub (summable_eval_add (summable_eval_sub hd1 hdy) hh1) hp,
      evalSeries_add (summable_eval_sub hd1 hdy) hh1,evalSeries_sub hd1 hdy]
  change (1-y)*D t y = (1-y)*t*y^1+t*evalSeries t (fun v ↦ y^2*W v) at he
  rw [evalSeries_scale,hW,pow_one] at he
  have hP := H_prevHigh_eq t y
  unfold F
  linear_combination he+t*y*hP

theorem A_kernel_identity {t y z : ℂ} (ht : ‖t‖<1/6) (hy : ‖y‖≤2) (hz : ‖z‖≤2) :
    H t 0 y z=t*z*(Q t y+H t 1 y z) := by
  have h0 : ‖(0:ℂ)‖≤2 := by norm_num
  have h1 : ‖(1:ℂ)‖≤2 := by norm_num
  have he := eval_transfer_equation (m:=1) ht (by norm_num : (0:ℝ)≤1)
    (hStat_bound h0 hy hz) (fun v hv ↦ by simpa only [one_mul] using finite_A_children y z v hv)
  let W : Label→ℂ := fun v ↦ dStat y v+hStat 1 1 y v+hStat 1 y z v
  have hs {W : Label→ℂ} (hW : evBound W 1) :=
    summable_evalSeries (by norm_num : (0:ℝ)≤1) hW ht
  have hd := hs (dStat_bound hy)
  have hh := hs (hStat_bound h1 h1 hy)
  have hh' := hs (hStat_bound h1 hy hz)
  have hW : evalSeries t W=Q t y+H t 1 y z := by
    unfold W Q D H
    rw [evalSeries_add (summable_eval_add hd hh) hh',evalSeries_add hd hh]
  change 1*H t 0 y z=1*t*0+t*evalSeries t (fun v ↦ z*W v) at he
  rw [evalSeries_scale,hW] at he
  linear_combination he

theorem H_kernel_identity {t x y z : ℂ} (ht : ‖t‖<1/6)
    (hx : ‖x‖≤2) (hy : ‖y‖≤2) (hz : ‖z‖≤2) :
    (1-x+t*x^2)*(1-y)*H t x y z =
      (1-x)*(1-y)*H t 0 y z+t*x^2*(1-y)*H t 1 y z+
        t*(1-x)*x*y*(H t 1 1 z-H t 1 y z) := by
  have h0 : ‖(0:ℂ)‖≤2 := by norm_num
  have h1 : ‖(1:ℂ)‖≤2 := by norm_num
  have b (a b : ℂ) (ha : ‖a‖≤2) (hb : ‖b‖≤2) := hStat_bound ha hb hz
  have hbHP : evBound (hpStat x y z) 2 := by
    intro v hv
    rw [hpStat_sub,show (2:ℝ)=1+1 by norm_num]
    exact evBound_sub (b x y hx hy) (b 0 y h0 hy) v hv
  have he := eval_transfer_equation ht (by norm_num : (0:ℝ)≤2) hbHP
    (finite_HP_children x y z)
  have hs (a b : ℂ) (ha : ‖a‖≤2) (hb : ‖b‖≤2) :=
    summable_evalSeries (by norm_num : (0:ℝ)≤1) (hStat_bound ha hb hz) ht
  have hh : evalSeries t (hpStat x y z)=H t x y z-H t 0 y z := by
    have he := evalSeries_congr (t:=t) (fun v _ ↦ hpStat_sub x y z v)
    rw [he]
    exact evalSeries_sub (hs x y hx hy) (hs 0 y h0 hy)
  let V₁ : Label→ℂ := fun v ↦ x^2*(1-y)*(hStat 1 y z v-hStat x y z v)
  let V₂ : Label→ℂ := fun v ↦ (1-x)*x*y*(hStat 1 1 z v-hStat 1 y z v)
  have h₁ : evalSeries t V₁ = x^2*(1-y)*(H t 1 y z-H t x y z) := by
    unfold V₁ H
    rw [evalSeries_scale,evalSeries_sub (hs 1 y h1 hy) (hs x y hx hy)]
  have h₂ : evalSeries t V₂ = (1-x)*x*y*(H t 1 1 z-H t 1 y z) := by
    unfold V₂ H
    rw [evalSeries_scale,evalSeries_sub (hs 1 1 h1 h1) (hs 1 y h1 hy)]
  have hV : evalSeries t (fun v ↦ V₁ v+V₂ v)=evalSeries t V₁+evalSeries t V₂ :=
    evalSeries_add (summable_eval_scale (summable_eval_sub (hs 1 y h1 hy) (hs x y hx hy)))
      (summable_eval_scale (summable_eval_sub (hs 1 1 h1 h1) (hs 1 y h1 hy)))
  change (1-x)*(1-y)*evalSeries t (hpStat x y z)
    =(1-x)*(1-y)*t*0+t*evalSeries t (fun v ↦ V₁ v+V₂ v) at he
  rw [hh,hV,h₁,h₂] at he
  linear_combination he

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

noncomputable def phi (t u z : ℂ) : ℂ := (1-t*z)/(1-u-t*z)

theorem B_kernel_identity {t u C y z : ℂ}
    (ht : ‖t‖<1/6) (hC : ‖C‖≤2) (hy : ‖y‖≤2) (hz : ‖z‖≤2)
    (ht0 : t≠0) (hC0 : C≠0) (hc : 1-C+t*C^2=0) (hu : t*C=u) :
    ((1-t*z)*(1-y)+u*y)*H t 1 y z =
      t*z*(1-y)*Q t y+u*y*H t 1 1 z := by
  have hH := H_kernel_identity ht hC hy hz
  rw [hc,zero_mul,zero_mul] at hH
  have hCeq : 1-C = -t*C^2 := by linear_combination hc
  rw [hCeq] at hH
  have h' : t*C^2*((1-y+u*y)*H t 1 y z-
      ((1-y)*H t 0 y z+u*y*H t 1 1 z))=0 := by
    rw [← hu]
    linear_combination -hH
  have he : (1-y+u*y)*H t 1 y z =
      (1-y)*H t 0 y z+u*y*H t 1 1 z :=
    sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero ht0 (pow_ne_zero _ hC0)))
  have hA := A_kernel_identity ht hy hz
  rw [hA] at he
  linear_combination he

theorem P_kernel_identity {t u C z : ℂ}
    (ht : ‖t‖<1/6) (hC : ‖C‖≤2) (hz : ‖z‖≤2) (hphi : ‖phi t u z‖≤2)
    (ht0 : t≠0) (hu0 : u≠0) (hC0 : C≠0) (hc : 1-C+t*C^2=0) (hu : t*C=u)
    (hE : 1-u-t*z≠0) :
    (1-t*z)*H t 1 1 z=t*z*Q t (phi t u z) := by
  let y := phi t u z
  let E : ℂ := 1-u-t*z
  have hpy : E*y=1-t*z := by
    dsimp [E,y,phi]
    field_simp [hE]
  have hk : (1-t*z)*(1-y)+u*y=0 := by
    dsimp [E] at hpy
    linear_combination -hpy
  have he := B_kernel_identity ht hC hphi hz ht0 hC0 hc hu
  change ((1-t*z)*(1-y)+u*y)*H t 1 y z =
    t*z*(1-y)*Q t y+u*y*H t 1 1 z at he
  rw [hk,zero_mul] at he
  have h' : u*((1-t*z)*H t 1 1 z-t*z*Q t y)=0 := by
    dsimp [E] at hpy
    linear_combination (t*z*Q t y-u*H t 1 1 z)*hpy-E*he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hu0)

theorem Q_kernel_identity {t u C z : ℂ}
    (ht : ‖t‖<1/6) (hC : ‖C‖≤2) (hz : ‖z‖≤2) (hphi : ‖phi t u z‖≤2)
    (ht0 : t≠0) (hu0 : u≠0) (hC0 : C≠0) (hc : 1-C+t*C^2=0) (hu : t*C=u)
    (hE : 1-u-t*z≠0) :
    (1-z+t*z^2)*Q t z=t*z+t*z^2*(F t-2)+t*z*(1-z)*Q t (phi t u z) := by
  have hD := D_kernel_identity ht hz
  have hP := P_kernel_identity ht hC hz hphi ht0 hu0 hC0 hc hu hE
  unfold Q at *
  linear_combination hD+(1-z)*hP

theorem Q_zero (t : ℂ) : Q t 0=0 := by
  unfold Q D H
  have hD : evalSeries t (dStat 0)=evalSeries t (fun _ => 0) := by
    apply evalSeries_congr
    intro v hv
    cases v with
    | down l => exact zero_pow (Nat.ne_of_gt (show 0<l from hv))
    | three _ _ _ => rfl
  have hH : evalSeries t (hStat 1 1 0)=evalSeries t (fun _ => 0) := by
    apply evalSeries_congr
    intro v hv
    cases v with
    | down l => rfl
    | three p l h =>
      obtain ⟨_,hh⟩ := hv
      simp [hStat,zero_pow (Nat.ne_of_gt hh)]
  rw [hD,hH]
  have hz (l : List Label) : evalWord (fun _ ↦ 0) l=0 := by
    induction l with
    | nil => rfl
    | cons v l ih => simp only [evalWord,List.map_cons,List.sum_cons,zero_add] at ih ⊢; exact ih
  simp [evalSeries,hz]

def seq (n : ℕ) : ℕ := (levels n).length

theorem evWord_constOne (l : List Label) :
    evalWord (fun _ ↦ (1:ℂ)) l=(l.length:ℂ) := by
  induction l with
  | nil => simp [evalWord]
  | cons v l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    have he : evalWord (fun _ ↦ (1:ℂ)) (v::l)=1+evalWord (fun _ ↦ (1:ℂ)) l := by
      simp [evalWord]
    rw [he,ih,add_comm]

set_option maxHeartbeats 1500000 in
theorem F_eq_countSeries {t : ℂ} (ht : ‖t‖<1/6) :
    F t = ∑' n : ℕ, (seq n:ℂ)*t^n := by
  have h1 : ‖(1:ℂ)‖≤2 := by norm_num
  have hd:=summable_evalSeries (by norm_num : (0:ℝ)≤1) (dStat_bound h1) ht
  have hh:=summable_evalSeries (by norm_num : (0:ℝ)≤1) (hStat_bound h1 h1 h1) ht
  have hC : evalSeries t (fun v ↦ dStat 1 v+hStat 1 1 1 v)=evalSeries t (fun _ ↦ 1) := by
    apply evalSeries_congr
    intro v hv
    cases v <;> simp [dStat,hStat]
  rw [evalSeries_add hd hh] at hC
  have he : F t=1+evalSeries t (fun _↦1) := by
    unfold F D H
    rw [← hC]
    ring
  have hCsm : evBound (fun _ ↦ (1:ℂ)) 1 := by
    intro v hv
    have hP : 1≤labelWeight v := Nat.one_le_pow _ _ (by decide)
    simp only [norm_one,one_mul]
    exact_mod_cast hP
  have hs : Summable (fun n : ℕ ↦ (seq (n+1):ℂ)*t^(n+1)) := by
    have hh := summable_evalSeries (by norm_num : (0:ℝ)≤1) hCsm ht
    simp only [evWord_constOne] at hh
    apply hh.congr
    intro n
    unfold seq
    rw [levels_counts,mul_comm]
  have hs' := (summable_nat_add_iff (f:=fun n : ℕ ↦ (seq n:ℂ)*t^n) 1).mp hs
  rw [he,← hs'.sum_add_tsum_nat_add 1,Finset.sum_range_one]
  simp only [pow_zero,mul_one]
  have h0 : seq 0=1 := rfl
  rw [h0,Nat.cast_one]
  congr 1
  unfold evalSeries seq
  apply tsum_congr
  intro n
  rw [evWord_constOne,levels_counts,mul_comm]

end A165542

namespace A165542
open Filter
open scoped Topology BigOperators

theorem analytic_H_marker {t : ℂ} (ht : ‖t‖<1/6) :
    AnalyticOnNhd ℂ (H t 1 1) { y : ℂ | ‖y‖<2 } := by
  have hopen : IsOpen { y : ℂ | ‖y‖<2 } := isOpen_lt continuous_norm continuous_const
  apply (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr
  have ht' : 6*‖t‖<1 := by linarith
  have hS := (summable_geometric_of_lt_one
    (mul_nonneg (by norm_num : 0≤(6:ℝ)) (norm_nonneg t)) ht').mul_left (2*‖t‖)
  refine Complex.differentiableOn_tsum_of_summable_norm hS ?_ hopen ?_
  · intro n
    have hA (l : List Label) : Differentiable ℂ (fun y ↦ evalWord (hStat 1 1 y) l) := by
      induction l with
      | nil => simp [evalWord,differentiable_const]
      | cons v l ih =>
        change Differentiable ℂ (fun y ↦ hStat 1 1 y v+evalWord (hStat 1 1 y) l)
        apply Differentiable.add _ ih
        cases v <;> simp [hStat,differentiable_const]
    have hD := hA (labelLevels n)
    exact (hD.const_mul (t^(n+1))).differentiableOn
  · intro n y hy
    have h1 : ‖(1:ℂ)‖≤2 := by norm_num
    have hN := evalWord_norm_le (hStat_bound h1 h1 (le_of_lt hy)) (labelLevels_OK n)
    have hW : (weightSum (labelLevels n):ℝ)≤2*6^n := by exact_mod_cast weightSum_bound n
    simp only [one_mul] at hN
    simp only [norm_mul,norm_pow]
    calc
      ‖t‖^(n+1)*‖evalWord (hStat 1 1 y) (labelLevels n)‖ ≤ ‖t‖^(n+1)*(2*6^n) :=
        mul_le_mul_of_nonneg_left (hN.trans hW) (pow_nonneg (norm_nonneg _) _)
      _ = 2*‖t‖*(6*‖t‖)^n := by rw [pow_succ,mul_pow]; ring


theorem analytic_Q_marker {t : ℂ} (ht : ‖t‖<1/6) :
    AnalyticOnNhd ℂ (Q t) { y : ℂ | ‖y‖<2 } := by
  intro z hz
  exact ((analytic_D_marker ht) z hz).add ((analytic_H_marker ht) z hz)

end A165542



namespace A165542Analytic
open Filter Set
open scoped Topology BigOperators ComplexOrder

lemma pole_iter_order {f : ℂ → ℂ} {a : ℂ} {n : ℤ}
    (hn : n < 0) (hord : meromorphicOrderAt f a = ↑n) (j : ℕ) :
    meromorphicOrderAt ((deriv^[j]) f) a = ↑(n-(j:ℤ)) := by
  induction j with
  | zero => simpa using hord
  | succ j ih =>
    simp only [Function.iterate_succ',Function.comp_apply]
    have hnz : (((n-(j:ℤ)) : ℤ) : ℂ) ≠ 0 := by
      have hneg : n-(j:ℤ) < 0 := by omega
      exact_mod_cast (ne_of_lt hneg)
    rw [meromorphicOrderAt_deriv_eq_sub_one hnz ih]
    congr 1
    omega

lemma order_ge_sum {ι : Type*} {s : Finset ι} {G : ι → ℂ → ℂ}
    {a : ℂ} {h : WithTop ℤ}
    (hm : ∀ i ∈ s, MeromorphicAt (G i) a)
    (ho : ∀ i ∈ s, h ≤ meromorphicOrderAt (G i) a) :
    h ≤ meromorphicOrderAt (fun z ↦ ∑ i ∈ s, G i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : meromorphicOrderAt (0 : ℂ → ℂ) a = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (by simp)
    simp only [Finset.sum_empty]
    change h ≤ meromorphicOrderAt (0 : ℂ → ℂ) a
    rw [hzero]
    exact le_top
  | @insert j s hjs ih =>
    have hh : (fun z ↦ ∑ i ∈ insert j s, G i z) =
        G j + (fun z ↦ ∑ i ∈ s, G i z) := by
      funext z
      simp [Finset.sum_insert hjs]
    rw [hh]
    have hm1 := hm j (Finset.mem_insert_self _ _)
    have hms (i) (hi : i ∈ s) := hm i (Finset.mem_insert_of_mem hi)
    have hm2 := MeromorphicAt.fun_sum hms
    have h1 := ho j (Finset.mem_insert_self _ _)
    have h2 := ih hms (fun i hi => ho i (Finset.mem_insert_of_mem hi))
    exact (le_min h1 h2).trans (meromorphicOrderAt_add hm1 hm2)

theorem ode_leading_zero_at_pole {f : ℂ → ℂ} {a : ℂ} {n : ℤ} {r : ℕ}
    (hn : n < 0) (hord : meromorphicOrderAt f a = ↑n)
    (coeff : ℕ → ℂ → ℂ) (hA : ∀ j, AnalyticAt ℂ (coeff j) a)
    (hODE : (fun z ↦ ∑ j ∈ Finset.range (r+1), coeff j z * ((deriv^[j]) f z))
       =ᶠ[𝓝[≠] a] 0) : coeff r a = 0 := by
  by_contra hLead
  let G : ℕ → ℂ → ℂ := fun j z ↦ coeff j z * ((deriv^[j]) f z)
  have hmer : MeromorphicAt f a :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hord]; exact_mod_cast (ne_of_lt hn))
  have hGj (j : ℕ) : MeromorphicAt (G j) a :=
    (hA j).meromorphicAt.mul (hmer.iterated_deriv (n:=j))
  have hdord (j : ℕ) := pole_iter_order hn hord j
  have hlow (j : ℕ) : (↑(n-(j:ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (G j) a := by
    change (↑(n-(j:ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (coeff j * ((deriv^[j]) f)) a
    rw [meromorphicOrderAt_mul (hA j).meromorphicAt (hmer.iterated_deriv (n:=j)), hdord j, add_comm]
    exact le_add_of_nonneg_right (hA j).meromorphicOrderAt_nonneg
  have hh : meromorphicOrderAt (G r) a = ↑(n-(r:ℤ)) := by
    change meromorphicOrderAt ((coeff r) * ((deriv^[r]) f)) a = ↑(n-(r:ℤ))
    rw [meromorphicOrderAt_mul_of_ne_zero (hA r) hLead, hdord r]
  let rest : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range r, G j z
  have hrest : (↑(n-(r:ℤ)+1) : WithTop ℤ) ≤ meromorphicOrderAt rest a := by
    refine order_ge_sum (fun j _ => hGj j) (fun j hj => ?_)
    have hnat := Finset.mem_range.mp hj
    have hin : n-(r:ℤ)+1 ≤ n-(j:ℤ) := by omega
    exact (WithTop.coe_le_coe.mpr hin).trans (hlow j)
  have hlt : meromorphicOrderAt (G r) a < meromorphicOrderAt rest a := by
    rw [hh]
    exact (WithTop.coe_lt_coe.mpr (by omega : n-(r:ℤ) < n-(r:ℤ)+1)).trans_le hrest
  have hsum := meromorphicOrderAt_add_eq_left_of_lt
      (MeromorphicAt.fun_sum (fun j (_ : j ∈ Finset.range r) => hGj j)) hlt
  have hc : G r + rest =ᶠ[𝓝[≠] a] (0 : ℂ → ℂ) := by
    filter_upwards [hODE] with z hz
    simpa [G,rest,Finset.sum_range_succ,add_comm] using hz
  have htop := meromorphicOrderAt_eq_top_iff.mpr hc
  rw [hsum,hh] at htop
  exact WithTop.coe_ne_top htop

theorem ode_polynomial_finite_poles {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPreconnected U) (hf : MeromorphicOn f U) {b : ℂ} (hb : b∈U)
    (r : ℕ) (P : ℕ → Polynomial ℂ) (hP : P r ≠ 0)
    (hODE : (fun z ↦ ∑ j ∈ Finset.range (r+1), (P j).eval z * ((deriv^[j]) f z))
      =ᶠ[𝓝[≠] b] 0) :
    Set.Finite {z | z∈U ∧ ∃ i : ℤ, i<0 ∧ meromorphicOrderAt f z = ↑i} := by
  let G : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range (r+1), (P j).eval z * ((deriv^[j]) f z)
  have hA (z : ℂ) (j : ℕ) : AnalyticAt ℂ (fun y => (P j).eval y) z := by
    have h := (analyticAt_id : AnalyticAt ℂ (fun x : ℂ => x) z).aeval_polynomial (P j)
    simpa [Polynomial.coe_aeval_eq_eval] using h
  have hG : MeromorphicOn G U := by
    intro z hz
    exact MeromorphicAt.fun_sum (fun j _ =>
      (hA z j).meromorphicAt.mul ((hf z hz).iterated_deriv (n:=j)))
  have hGb : meromorphicOrderAt G b = ⊤ := meromorphicOrderAt_eq_top_iff.mpr hODE
  refine (Polynomial.finite_setOfPred_isRoot hP).subset ?_
  rintro z ⟨hz,i,hi,hoi⟩
  have hGz : meromorphicOrderAt G z = ⊤ := by
    by_contra ht
    exact (hG.meromorphicOrderAt_ne_top_of_isPreconnected hU hz hb ht) hGb
  have hODEz := meromorphicOrderAt_eq_top_iff.mp hGz
  exact ode_leading_zero_at_pole hi hoi (fun j y => (P j).eval y) (hA z) hODEz

theorem not_poly_ode_of_infinite_poles {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPreconnected U) (hf : MeromorphicOn f U) {b : ℂ} (hb : b∈U)
    (hinf : Set.Infinite {z | z∈U ∧ ∃ i : ℤ, i<0 ∧ meromorphicOrderAt f z = ↑i}) :
    ¬ ∃ (r : ℕ) (P : ℕ → Polynomial ℂ), P r ≠ 0 ∧
      (fun z ↦ ∑ j ∈ Finset.range (r+1), (P j).eval z * ((deriv^[j]) f z))
        =ᶠ[𝓝[≠] b] 0 := by
  rintro ⟨r,P,hP,hODE⟩
  exact hinf (ode_polynomial_finite_poles hU hf hb r P hP hODE)



theorem denominator_zero_between_same_residue_poles {a b : ℝ} {D : ℝ → ℝ}
    (hab : a < b) (hD : ContinuousOn D (Set.Ioo a b))
    (hleft : Tendsto D (𝓝[>] a) atBot) (hright : Tendsto D (𝓝[<] b) atTop) :
    ∃ x ∈ Set.Ioo a b, D x=0 := by
  obtain ⟨m,ham,hmb⟩ := exists_between hab
  have hel : ∀ᶠ x in 𝓝[>] a, x < m :=
    (eventually_lt_nhds ham).filter_mono nhdsWithin_le_nhds
  have her : ∀ᶠ y in 𝓝[<] b, m < y :=
    (eventually_gt_nhds hmb).filter_mono nhdsWithin_le_nhds
  have hea : ∀ᶠ x in 𝓝[>] a, a < x := eventually_mem_nhdsWithin
  have heb : ∀ᶠ y in 𝓝[<] b, y < b := eventually_mem_nhdsWithin
  obtain ⟨x,hax,hxm,hx0⟩ := (hea.and (hel.and (hleft.eventually_lt_atBot 0))).exists
  obtain ⟨y,hyb,hmy,hy0⟩ := (heb.and (her.and (hright.eventually_gt_atTop 0))).exists
  have hsub : Set.Icc x y ⊆ Set.Ioo a b :=
    fun z hz => ⟨hax.trans_le hz.1,hz.2.trans_lt hyb⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (D x) (D y) := ⟨hx0.le,hy0.le⟩
  obtain ⟨z,hz,hDz⟩ := intermediate_value_Icc
    (hxm.trans hmy).le (hD.mono hsub) h0
  exact ⟨z,hsub hz,hDz⟩

theorem infinite_interlacing_zeros {D : ℝ → ℝ} (p : ℕ → ℝ)
    (hp : StrictMono p)
    (hD : ∀ n, ContinuousOn D (Set.Ioo (p n) (p (n+1))))
    (hL : ∀ n, Tendsto D (𝓝[>] (p n)) atBot)
    (hR : ∀ n, Tendsto D (𝓝[<] (p (n+1))) atTop) :
    ∃ q : ℕ → ℝ, StrictMono q ∧ ∀ n, q n ∈ Set.Ioo (p n) (p (n+1)) ∧ D (q n)=0 := by
  have hex (n : ℕ) := denominator_zero_between_same_residue_poles
    (hp (Nat.lt_succ_self _)) (hD n) (hL n) (hR n)
  choose q hq hqzero using hex
  refine ⟨q,strictMono_nat_of_lt_succ (fun n => (hq n).2.trans (hq (n+1)).1),?_⟩
  exact fun n => ⟨hq n,hqzero n⟩

theorem quotient_true_pole_of_denominator_root
    {N D : ℂ → ℂ} {a : ℂ}
    (hN : AnalyticAt ℂ N a) (hD : AnalyticAt ℂ D a)
    (hN0 : N a ≠ 0) (hD0 : D a=0) (hG : ¬ D =ᶠ[𝓝[≠] a] 0) :
    ∃ i : ℤ, i<0 ∧ meromorphicOrderAt (fun z ↦ 1+N z / D z) a = ↑i := by
  have hOn : analyticOrderAt N a=0 := hN.analyticOrderAt_eq_zero.mpr hN0
  have hNorder : meromorphicOrderAt N a=0 := by simp [hN.meromorphicOrderAt_eq,hOn]
  cases hOd : analyticOrderAt D a with
  | top =>
    have htd : meromorphicOrderAt D a=⊤ := by
      rw [hD.meromorphicOrderAt_eq,hOd,ENat.map_top]
    exact False.elim (hG (meromorphicOrderAt_eq_top_iff.mp htd))
  | coe k =>
    have hk0 : k≠0 := by
      intro hk
      subst k
      exact (hD.analyticOrderAt_ne_zero.mpr hD0) (by simpa using hOd)
    have hDorder : meromorphicOrderAt D a=↑(k : ℤ) := by
      rw [hD.meromorphicOrderAt_eq,hOd,ENat.map_natCast]
    have hQorder : meromorphicOrderAt (N/D) a=↑(-(k : ℤ)) := by
      rw [meromorphicOrderAt_div hN.meromorphicAt hD.meromorphicAt,hNorder,hDorder]
      rw [zero_sub, WithTop.LinearOrderedAddCommGroup.coe_neg]
    have hlo : -(k:ℤ)<0 := by omega
    refine ⟨-(k:ℤ),hlo,?_⟩
    have h1o : meromorphicOrderAt (1 : ℂ → ℂ) a=0 := by
      rw [meromorphicOrderAt_const_ofNat]
      simp
    have hlt : meromorphicOrderAt (N/D) a < meromorphicOrderAt (1 : ℂ → ℂ) a := by
      rwa [hQorder,h1o,← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hm : MeromorphicAt (1 : ℂ → ℂ) a := analyticAt_const (v:=(1:ℂ)) |>.meromorphicAt
    change meromorphicOrderAt ((1 : ℂ → ℂ)+N/D) a = _
    rw [add_comm]
    exact (meromorphicOrderAt_add_eq_left_of_lt hm hlt).trans hQorder



theorem interlacing_quotient_not_poly_ode
    {N D : ℂ → ℂ} {U : Set ℂ} {Dreal : ℝ → ℝ}
    (hU : IsPreconnected U) (hN : MeromorphicOn N U) (hD : MeromorphicOn D U)
    {b : ℂ} (hb : b∈U) (hDb : AnalyticAt ℂ D b) (hDb0 : D b≠0)
    (p : ℕ → ℝ) (hp : StrictMono p)
    (hDreal : ∀ i, ContinuousOn Dreal (Set.Ioo (p i) (p (i+1))))
    (hL : ∀ i, Tendsto Dreal (𝓝[>] (p i)) atBot)
    (hR : ∀ i, Tendsto Dreal (𝓝[<] (p (i+1))) atTop)
    (hLocal : ∀ i x, x ∈ Set.Ioo (p i) (p (i+1)) →
      (x : ℂ) ∈ U ∧ AnalyticAt ℂ N x ∧ AnalyticAt ℂ D x ∧
      N x ≠ 0 ∧ D x = (Dreal x : ℂ)) :
    ¬ ∃ (r : ℕ) (P : ℕ → Polynomial ℂ), P r ≠ 0 ∧
      (fun z ↦ ∑ j ∈ Finset.range (r+1), (P j).eval z *
        ((deriv^[j]) (fun y ↦ 1+N y/D y) z))
        =ᶠ[𝓝[≠] b] 0 := by
  have hf : MeromorphicOn (fun y ↦ 1+N y/D y) U := by
    intro z hz
    exact (analyticAt_const (v:=(1:ℂ))).meromorphicAt.fun_add
      ((hN z hz).fun_div (hD z hz))
  have hDborder : meromorphicOrderAt D b = 0 := by
    simp [hDb.meromorphicOrderAt_eq, hDb.analyticOrderAt_eq_zero.mpr hDb0]
  obtain ⟨q,hq,hqi⟩ := infinite_interlacing_zeros p hp hDreal hL hR
  apply not_poly_ode_of_infinite_poles hU hf hb
  let f : ℕ → ℂ := fun n => (q n : ℂ)
  have hfinj : Function.Injective f := Complex.ofReal_injective.comp hq.injective
  apply Set.infinite_of_injective_forall_mem hfinj
  intro i
  obtain ⟨hUi,hNi,hDi,hN0,hD0⟩ := hLocal i (q i) (hqi i).1
  change (q i : ℂ) ∈ U ∧ _
  refine ⟨hUi,quotient_true_pole_of_denominator_root hNi hDi hN0 ?_ ?_⟩
  · rw [hD0, (hqi i).2, Complex.ofReal_zero]
  · intro hg
    have htop := meromorphicOrderAt_eq_top_iff.mpr hg
    have hn : meromorphicOrderAt D b ≠ ⊤ := by rw [hDborder]; simp
    exact (hD.meromorphicOrderAt_ne_top_of_isPreconnected hU hb hUi hn) htop



theorem infinitely_many_distinct_resonances
    {q g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (q0 : q 0=0) (qc : q c=1) (g1 : 1 < g c)
    (hgpos : ∀ x ∈ Set.Icc 0 c, 0 < g x)
    (hq : StrictMonoOn q (Set.Icc 0 c)) (hg : MonotoneOn g (Set.Icc 0 c))
    (hqc : ContinuousOn q (Set.Icc 0 c)) (hgc : ContinuousOn g (Set.Icc 0 c)) :
    ∃ p : ℕ → ℝ, StrictMono p ∧
      (∀ n, p n ∈ Set.Ioo 0 c ∧ g (p n)*q (p n)^(n+1) = 1) ∧
      ∀ n : ℕ, StrictMonoOn (fun x ↦ g x*q x^(n+1)) (Set.Icc 0 c) := by
  let s := Set.Icc (0:ℝ) c
  let G : ℕ → ℝ → ℝ := fun n x => g x * q x^(n+1)
  have h0s : (0:ℝ) ∈ s := ⟨le_rfl,hc.le⟩
  have hcs : c ∈ s := ⟨hc.le,le_rfl⟩
  have hqn (x : ℝ) (hx : x∈s) : 0 ≤ q x := q0 ▸ hq.monotoneOn h0s hx hx.1
  have hmono (n : ℕ) : StrictMonoOn (G n) s := by
    intro x hx y hy hxy
    have hpow : q x^(n+1) < q y^(n+1) :=
      pow_lt_pow_left₀ (hq hx hy hxy) (hqn x hx) (Nat.succ_ne_zero n)
    exact (mul_le_mul_of_nonneg_right (hg hx hy hxy.le) (pow_nonneg (hqn x hx) _)).trans_lt
      (mul_lt_mul_of_pos_left hpow (hgpos y hy))
  have hG0 (n : ℕ) : G n 0 = 0 := by simp [G,q0]
  have hGc (n : ℕ) : G n c = g c := by simp [G,qc]
  have hroots (n : ℕ) : ∃ x ∈ Set.Ioo 0 c, G n x=1 := by
    have h1 : (1:ℝ) ∈ Set.Icc (G n 0) (G n c) := by rw [hG0,hGc]; exact ⟨zero_le_one,g1.le⟩
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hc.le (hgc.mul (hqc.pow (n+1))) h1
    change G n x=1 at he
    refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,he⟩
    · intro hz
      rw [← hz,hG0] at he
      exact zero_ne_one he
    · intro hz
      rw [hz,hGc] at he
      exact g1.ne he.symm
  choose p hp hp1 using hroots
  refine ⟨p,strictMono_nat_of_lt_succ ?_,(fun n => ⟨hp n,hp1 n⟩),hmono⟩
  intro n
  have hps (i : ℕ) : p i ∈ s := ⟨(hp i).1.le,(hp i).2.le⟩
  have hqp : q (p n) < 1 := qc ▸ hq (hps n) hcs (hp n).2
  have hGn : G (n+1) (p n) = q (p n) := by
    change g (p n)*q (p n)^((n+1)+1) = _
    rw [pow_succ,← mul_assoc]
    change G n (p n) * q (p n) = _
    rw [hp1,one_mul]
  exact lt_of_not_ge (fun h =>
    not_lt_of_ge ((hmono (n+1)).monotoneOn (hps (n+1)) (hps n) h)
      (by rwa [hGn,hp1]))



noncomputable def H (u : ℝ) : ℝ := 4*u^2/(1-u)^3
noncomputable def dReal (u : ℝ) : ℝ := Real.sqrt (1-H u)
noncomputable def qReal (u : ℝ) : ℝ := (1-dReal u)/(1+dReal u)
noncomputable def gReal (u : ℝ) : ℝ := (1+qReal u)/(1-u)
noncomputable def wReal (u : ℝ) : ℝ := (u+qReal u)/(1+u*qReal u)

theorem H_mono : StrictMonoOn H (Set.Icc 0 ((1:ℝ)/2)) := by
  intro u hu v hv huv
  have hu0 : 0 ≤ u := hu.1
  have hV : 0 < 1-v := by linarith [hv.2]
  have hd : (1-v)^3 ≤ (1-u)^3 := by
    exact (pow_lt_pow_left₀ (sub_lt_sub_left huv 1) hV.le (by decide)).le
  have hn : 4*u^2 < 4*v^2 := by
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ huv hu0 (by decide)) (by norm_num)
  dsimp [H]
  exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg u))
    (pow_pos hV 3) hd).trans_lt (div_lt_div_of_pos_right hn (pow_pos hV 3))

theorem H_cont : ContinuousOn H (Set.Icc 0 ((1:ℝ)/2)) := by
  have hu (u : ℝ) (h : u ∈ Set.Icc 0 ((1:ℝ)/2)) : 0 < 1-u := by linarith [h.2]
  unfold H
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  exact fun u h => pow_ne_zero 3 (hu u h).ne'

theorem critical_exists_unique : ∃! c : ℝ, c ∈ Set.Ioo 0 ((1:ℝ)/2) ∧ H c=1 := by
  have h0 : H 0=0 := by norm_num [H]
  have h1 : H ((1:ℝ)/2)=8 := by norm_num [H]
  have hmem : (1:ℝ) ∈ Icc (H 0) (H ((1:ℝ)/2)) := by rw [h0,h1]; constructor <;> norm_num
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/2) H_cont hmem
  have hco : c ∈ Set.Ioo 0 ((1:ℝ)/2) := by
    refine ⟨lt_of_le_of_ne hc.1 ?_,lt_of_le_of_ne hc.2 ?_⟩
    · intro h
      rw [← h,h0] at he
      norm_num at he
    · intro h
      rw [h,h1] at he
      norm_num at he
  refine ⟨c,⟨hco,he⟩,?_⟩
  intro y hy
  exact H_mono.injOn ⟨hy.1.1.le,hy.1.2.le⟩ hc (hy.2.trans he.symm)

theorem a165542_resonances :
    ∃ c : ℝ, c ∈ Set.Ioo 0 ((1:ℝ)/2) ∧ H c=1 ∧
      ∃ p : ℕ → ℝ, StrictMono p ∧
       (∀ n, p n ∈ Set.Ioo 0 c ∧ gReal (p n)*qReal (p n)^(n+1)=1) ∧
       ∀ n : ℕ, StrictMonoOn (fun x ↦ gReal x*qReal x^(n+1)) (Set.Icc 0 c) := by
  obtain ⟨c,⟨hc,hc1⟩,_⟩ := critical_exists_unique
  refine ⟨c,hc,hc1,?_⟩
  let s := Set.Icc (0:ℝ) c
  have hsub : s ⊆ Set.Icc 0 ((1:ℝ)/2) := fun _ hx => ⟨hx.1,hx.2.trans hc.2.le⟩
  have hcs : c∈s := ⟨hc.1.le,le_rfl⟩
  have h0s : (0:ℝ)∈s := ⟨le_rfl,hc.1.le⟩
  have hdn (u : ℝ) : 0 ≤ dReal u := Real.sqrt_nonneg _
  have hdd (u : ℝ) : 0 < 1+dReal u := by linarith [hdn u]
  have hud (u : ℝ) (hu : u∈s) : 0 < 1-u := by linarith [hu.2,hc.2]
  have hq0 : qReal 0=0 := by norm_num [qReal,dReal,H]
  have hqc : qReal c=1 := by simp [qReal,dReal,hc1]
  have hdm : StrictAntiOn dReal s := by
    intro u hu v hv huv
    have hH (x : ℝ) (hx : x ∈ s) : 0 ≤ 1-H x := by
      rw [sub_nonneg, ← hc1]
      exact H_mono.monotoneOn (hsub hx) (hsub hcs) hx.2
    exact Real.strictMonoOn_sqrt (hH v hv) (hH u hu)
      (sub_lt_sub_left (H_mono (hsub hu) (hsub hv) huv) 1)
  have hqm : StrictMonoOn qReal s := by
    intro u hu v hv huv
    have h := hdm hu hv huv
    unfold qReal
    apply (div_lt_div_iff₀ (hdd u) (hdd v)).mpr
    nlinarith
  have hqp (u : ℝ) (hu : u∈s) : 0 ≤ qReal u := hq0 ▸ hqm.monotoneOn h0s hu hu.1
  have hqcont : ContinuousOn qReal s := by
    have hdc : ContinuousOn dReal s := by
      unfold dReal
      exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (H_cont.mono hsub))
    unfold qReal
    exact (continuousOn_const.sub hdc).div (continuousOn_const.add hdc)
      (fun u _ => (hdd u).ne')
  have hgpos (u : ℝ) (hu : u∈s) : 0 < gReal u :=
    div_pos (by linarith [hqp u hu]) (hud u hu)
  have hgm : MonotoneOn gReal s := by
    intro u hu v hv huv
    unfold gReal
    have hn : 1+qReal u ≤ 1+qReal v := add_le_add_right (hqm.monotoneOn hu hv huv) _
    calc
      (1+qReal u)/(1-u) ≤ (1+qReal u)/(1-v) :=
        div_le_div_of_nonneg_left (by linarith [hqp u hu]) (hud v hv) (by linarith)
      _ ≤ (1+qReal v)/(1-v) := div_le_div_of_nonneg_right hn (hud v hv).le
  have hg1 : 1 < gReal c := by
    unfold gReal
    rw [hqc]
    exact (lt_div_iff₀ (hud c hcs)).mpr (by linarith [hc.1])
  have hgcont : ContinuousOn gReal s := by
    unfold gReal
    exact (continuousOn_const.add hqcont).div (by fun_prop) fun u hu => (hud u hu).ne'
  exact infinitely_many_distinct_resonances hc.1 hq0 hqc hg1 hgpos hqm hgm hqcont hgcont



theorem one_positive_numerator_reciprocal_side_limits
    {A B C D : ℝ → ℝ} {a : ℝ}
    (hA : ContinuousAt A a) (hB : ContinuousAt B a) (hC : ContinuousAt C a)
    (hA0 : A a=0) (hC0 : 0<C a)
    (hLeft : ∀ᶠ x in 𝓝[<] a, 0<A x) (hRight : ∀ᶠ x in 𝓝[>] a, A x<0)
    (hDLeft : (fun x ↦ B x+C x/A x) =ᶠ[𝓝[<] a] D)
    (hDRight : (fun x ↦ B x+C x/A x) =ᶠ[𝓝[>] a] D) :
    Tendsto D (𝓝[<] a) atTop ∧ Tendsto D (𝓝[>] a) atBot := by
  have hAL : Tendsto A (𝓝[<] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hLeft⟩
    simpa only [hA0] using hA.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] a ≤ 𝓝 a)
  have hAR : Tendsto A (𝓝[>] a) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hRight⟩
    simpa only [hA0] using hA.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)
  have hinvL := tendsto_inv_nhdsGT_zero.comp hAL
  have hinvR := tendsto_inv_nhdsLT_zero.comp hAR
  have hpL := (hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] a ≤ 𝓝 a)).pos_mul_atTop hC0 hinvL
  have hpR := (hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)).pos_mul_atBot hC0 hinvR
  have hl := hpL.atTop_add (hB.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] a ≤ 𝓝 a))
  have hr := hpR.atBot_add (hB.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a))
  refine ⟨?_,?_⟩
  · exact (show Tendsto (fun x ↦ B x+C x/A x) (𝓝[<] a) atTop from
      by simpa only [Function.comp_apply,div_eq_mul_inv,add_comm] using hl).congr' hDLeft
  · exact (show Tendsto (fun x ↦ B x+C x/A x) (𝓝[>] a) atBot from
      by simpa only [Function.comp_apply,div_eq_mul_inv,add_comm] using hr).congr' hDRight



noncomputable def lambertTerm (w q g : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  w z^(k+1)/(1-g z*q z^k)

noncomputable def lambertMasked (I : ℕ → Prop) [DecidablePred I] (w q g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' k, if I k then lambertTerm w q g k z else 0

theorem lambertTailUniform
    {w q g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hw : AnalyticOnNhd ℂ w S) (hq : AnalyticOnNhd ℂ q S) (hg : AnalyticOnNhd ℂ g S)
    {θ M : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ<1) (hM : 0 ≤ M)
    (hb : ∀ z ∈ S, ‖w z‖ ≤ θ ∧ ‖q z‖ ≤ θ ∧ ‖g z‖ ≤ M)
    (I : ℕ → Prop) [DecidablePred I] :
    ∃ K : ℕ,
      (∀ z ∈ S, Summable (fun k ↦ if I k then lambertTerm w q g k z else 0)) ∧
      AnalyticOnNhd ℂ (fun z ↦ ∑' n, if I (K+n) then lambertTerm w q g (K+n) z else 0) S := by
  classical
  have ht : Tendsto (fun k : ℕ ↦ M*θ^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul M
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)))
  have den (z : ℂ) (hz : z∈S) (k : ℕ) (hk : K≤k) : (1:ℝ)/2 ≤ ‖1-g z*q z^k‖ := by
    obtain ⟨_,hqz,hgz⟩ := hb z hz
    have hgp : ‖g z * q z^k‖ ≤ M*θ^k := by
      rw [norm_mul,norm_pow]
      exact mul_le_mul hgz (pow_le_pow_left₀ (norm_nonneg _) hqz _) (pow_nonneg (norm_nonneg _) _) hM
    have ht := (norm_sub_norm_le (1:ℂ) (g z * q z^k))
    rw [norm_one] at ht
    linarith [hK k hk]
  have terms (n : ℕ) (z : ℂ) (hz : z∈S) : ‖lambertTerm w q g (K+n) z‖ ≤ 2 * θ^n := by
    unfold lambertTerm
    rw [norm_div,norm_pow]
    have hd := den z hz (K+n) (Nat.le_add_right _ _)
    have hwr : ‖w z‖^(K+n+1) ≤ θ^n := by
      apply (pow_le_pow_left₀ (norm_nonneg _) (hb z hz).1 _).trans
      rw [show K+n+1=K+1+n by omega,pow_add]
      exact mul_le_of_le_one_left (pow_nonneg hθ0 _) (pow_le_one₀ hθ0 hθ1.le)
    exact (div_le_div_of_nonneg_right hwr (by positivity)).trans
      ((div_le_div_of_nonneg_left (pow_nonneg hθ0 _) (by norm_num) hd).trans_eq (by ring))
  have hF (n : ℕ) (z : ℂ) (hz : z∈S) :
      ‖if I (K+n) then lambertTerm w q g (K+n) z else 0‖ ≤ 2*θ^n := by
    split_ifs with h
    · exact terms n z hz
    · simp [pow_nonneg hθ0]
  have hdiff (n : ℕ) : DifferentiableOn ℂ
      (fun z ↦ if I (K+n) then lambertTerm w q g (K+n) z else 0) S := by
    by_cases hi : I (K+n)
    · simpa only [if_pos hi] using (show DifferentiableOn ℂ (lambertTerm w q g (K+n)) S from by
        intro z hz
        have hd : 1-g z*q z^(K+n) ≠ 0 := by
          intro he
          have hu := den z hz (K+n) (Nat.le_add_right _ _)
          rw [he,norm_zero] at hu
          norm_num at hu
        exact (((hw z hz).pow _).div
          (analyticAt_const.sub ((hg z hz).mul ((hq z hz).pow _))) hd).differentiableAt.differentiableWithinAt)
    · simp [hi,differentiableOn_const]
  have hsum := (summable_geometric_of_lt_one hθ0 hθ1).mul_left (2:ℝ)
  refine ⟨K,?_,(Complex.analyticOnNhd_iff_differentiableOn hS).mpr
    (Complex.differentiableOn_tsum_of_summable_norm hsum hdiff hS hF)⟩
  intro z hz
  apply (summable_nat_add_iff K).mp
  have hassoc : (fun n ↦ if I (K+n) then lambertTerm w q g (K+n) z else 0)
      = (fun n ↦ if I (n+K) then lambertTerm w q g (n+K) z else 0) := by
    funext n
    rw [Nat.add_comm]
  rw [← hassoc]
  exact hsum.of_norm_bounded (fun n => hF n z hz)



theorem lambertLocalDecomp
    {w q g : ℂ → ℂ} {a : ℂ} (hw : AnalyticAt ℂ w a) (hq : AnalyticAt ℂ q a)
    (hg : AnalyticAt ℂ g a) (hw1 : ‖w a‖<1) (hq1 : ‖q a‖<1)
    (I : ℕ → Prop) [DecidablePred I] :
    ∃ (K : ℕ) (T : ℂ → ℂ), AnalyticAt ℂ T a ∧
      (∀ᶠ z in 𝓝 a, Summable (fun k ↦ if I k then lambertTerm w q g k z else 0)) ∧
      (fun z ↦ (∑ k ∈ Finset.range K, if I k then lambertTerm w q g k z else 0)+T z)
        =ᶠ[𝓝 a] lambertMasked I w q g := by
  obtain ⟨θ,hθa,hθ1⟩ := exists_between (max_lt hw1 hq1)
  have hθ0 : 0 ≤ θ := (norm_nonneg (w a)).trans ((le_max_left _ _).trans hθa.le)
  let M : ℝ := ‖g a‖+1
  have hM : 0≤M := by dsimp [M]; positivity
  have hew : ∀ᶠ z in 𝓝 a, ‖w z‖<θ :=
    hw.continuousAt.norm.tendsto.eventually (eventually_lt_nhds ((le_max_left _ _).trans_lt hθa))
  have heq : ∀ᶠ z in 𝓝 a, ‖q z‖<θ :=
    hq.continuousAt.norm.tendsto.eventually (eventually_lt_nhds ((le_max_right _ _).trans_lt hθa))
  have heg : ∀ᶠ z in 𝓝 a, ‖g z‖<M :=
    hg.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by dsimp [M]; linarith))
  have he : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ w z ∧ AnalyticAt ℂ q z ∧ AnalyticAt ℂ g z ∧
      ‖w z‖<θ ∧ ‖q z‖<θ ∧ ‖g z‖<M :=
    hw.eventually_analyticAt.and (hq.eventually_analyticAt.and
      (hg.eventually_analyticAt.and (hew.and (heq.and heg))))
  obtain ⟨S,hSp,hS,ha⟩ := eventually_nhds_iff.mp he
  have hbox (z : ℂ) (hz : z∈S) : ‖w z‖≤θ ∧ ‖q z‖≤θ ∧ ‖g z‖≤M := by
    obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hSp z hz
    exact ⟨h₁.le,h₂.le,h₃.le⟩
  obtain ⟨K,hSm,hTa⟩ := lambertTailUniform hS (fun z hz ↦ (hSp z hz).1)
    (fun z hz ↦ (hSp z hz).2.1) (fun z hz ↦ (hSp z hz).2.2.1) hθ0 hθ1 hM hbox I
  let T : ℂ → ℂ := fun z ↦ ∑' n, if I (K+n) then lambertTerm w q g (K+n) z else 0
  have heS : ∀ᶠ z in 𝓝 a, z∈S := hS.mem_nhds ha
  refine ⟨K,T,hTa a ha,heS.mono hSm,?_⟩
  filter_upwards [hS.mem_nhds ha] with z hz
  unfold lambertMasked
  simpa only [T,Nat.add_comm K] using (hSm z hz).sum_add_tsum_nat_add K

theorem lambertMasked_meromorphicAt
    {w q g : ℂ → ℂ} {a : ℂ} (hw : AnalyticAt ℂ w a) (hq : AnalyticAt ℂ q a)
    (hg : AnalyticAt ℂ g a) (hw1 : ‖w a‖<1) (hq1 : ‖q a‖<1)
    (I : ℕ → Prop) [DecidablePred I] :
    MeromorphicAt (lambertMasked I w q g) a := by
  obtain ⟨K,T,hTa,_,he⟩ := lambertLocalDecomp hw hq hg hw1 hq1 I
  have hm (k : ℕ) : MeromorphicAt (fun z ↦ if I k then lambertTerm w q g k z else 0) a := by
    by_cases hi : I k
    · simp only [if_pos hi,lambertTerm]
      exact ((hw.pow _).meromorphicAt).fun_div
        (analyticAt_const.sub (hg.mul (hq.pow _))).meromorphicAt
    · simp [hi, analyticAt_const.meromorphicAt]
  apply ((MeromorphicAt.fun_sum (fun k (_ : k∈Finset.range K) ↦ hm k)).fun_add hTa.meromorphicAt).congr
  exact he.filter_mono nhdsWithin_le_nhds

theorem lambertMasked_analyticAt
    {w q g : ℂ → ℂ} {a : ℂ} (hw : AnalyticAt ℂ w a) (hq : AnalyticAt ℂ q a)
    (hg : AnalyticAt ℂ g a) (hw1 : ‖w a‖<1) (hq1 : ‖q a‖<1)
    (I : ℕ → Prop) [DecidablePred I] (hden : ∀ k, I k → 1-g a*q a^k≠0) :
    AnalyticAt ℂ (lambertMasked I w q g) a := by
  obtain ⟨K,T,hTa,_,he⟩ := lambertLocalDecomp hw hq hg hw1 hq1 I
  have hm (k : ℕ) : AnalyticAt ℂ (fun z ↦ if I k then lambertTerm w q g k z else 0) a := by
    by_cases hi : I k
    · simp only [if_pos hi,lambertTerm]
      exact (hw.pow _).div (analyticAt_const.sub (hg.mul (hq.pow _))) (hden k hi)
    · simpa only [if_neg hi] using (analyticAt_const (v:=(0:ℂ)) : AnalyticAt ℂ _ a)
  exact (((Finset.range K).analyticAt_fun_sum (fun k _ ↦ hm k)).add hTa).congr he



theorem lambert_split_one_at
    {w q g : ℂ → ℂ} {a : ℂ} (hw : AnalyticAt ℂ w a) (hq : AnalyticAt ℂ q a)
    (hg : AnalyticAt ℂ g a) (hw1 : ‖w a‖<1) (hq1 : ‖q a‖<1) (n : ℕ) :
    (fun z ↦ lambertTerm w q g n z + lambertMasked (· ≠ n) w q g z)
      =ᶠ[𝓝 a] lambertMasked (fun _ ↦ True) w q g := by
  obtain ⟨_,_,_,hS,_⟩ := lambertLocalDecomp hw hq hg hw1 hq1 (fun _ ↦ True)
  filter_upwards [hS] with z hz
  have hs : Summable (fun k ↦ lambertTerm w q g k z) := by simpa using hz
  simpa only [lambertMasked, if_true, not_true_eq_false, ite_not] using
    (hs.tsum_eq_add_tsum_ite n).symm

noncomputable def HC (u : ℂ) : ℂ := 4*u^2/(1-u)^3
noncomputable def dC (u : ℂ) : ℂ := Complex.sqrt (1-HC u)
noncomputable def qC (u : ℂ) : ℂ := (1-dC u)/(1+dC u)
noncomputable def gC (u : ℂ) : ℂ := (1+qC u)/(1-u)
noncomputable def wC (u : ℂ) : ℂ := (u+qC u)/(1+u*qC u)
noncomputable def Ucomplex (u : ℂ) : ℂ := (u+qC u)/((1-u)*(1-qC u))

theorem HC_real (u : ℝ) : HC u = (H u : ℂ) := by simp [HC,H]
theorem dC_real {u : ℝ} (hd : H u ≤ 1) : dC u=(dReal u : ℂ) := by
  have h : (0 : ℂ) ≤ (↑(1-H u):ℂ) := Complex.zero_le_real.mpr (sub_nonneg.mpr hd)
  unfold dC dReal
  have hspec : (1:ℂ)-HC u = (↑(1-H u):ℂ) := by simp [HC_real]
  rw [hspec,Complex.sqrt_of_nonneg h,Complex.ofReal_re]

theorem qC_real {u : ℝ} (hd : H u ≤ 1) : qC u=(qReal u : ℂ) := by
  simp [qC,qReal,dC_real hd]
theorem gC_real {u : ℝ} (hd : H u ≤ 1) : gC u=(gReal u : ℂ) := by
  simp [gC,gReal,qC_real hd]
theorem wC_real {u : ℝ} (hd : H u ≤ 1) : wC u=(wReal u : ℂ) := by
  simp [wC,wReal,qC_real hd]

theorem real_interior_parameters
    {c u : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Set.Ioo 0 c) :
    H u<1 ∧ 0<dReal u ∧ dReal u<1 ∧ 0<qReal u ∧ qReal u<1 ∧
    1<gReal u ∧ 0<wReal u ∧ wReal u<1 := by
  have hU : u ∈ Set.Icc 0 ((1:ℝ)/2) := ⟨hu.1.le,(hu.2.trans hc.2).le⟩
  have hC : c ∈ Set.Icc 0 ((1:ℝ)/2) := ⟨hc.1.le,hc.2.le⟩
  have hh := H_mono hU hC hu.2
  rw [hc1] at hh
  have hH0 : 0 < H u := by
    unfold H
    have h1u : 0<1-u := by linarith [hU.2]
    have hu0 := hu.1
    positivity
  have hd0 : 0 < dReal u := Real.sqrt_pos.mpr (sub_pos.mpr hh)
  have hd1 : dReal u < 1 := by
    unfold dReal
    apply (Real.sqrt_lt' (by norm_num)).2
    linarith
  have hq0 : 0<qReal u := div_pos (sub_pos.mpr hd1) (by linarith)
  have hq1 : qReal u<1 := (div_lt_iff₀ (by linarith : 0<1+dReal u)).mpr (by linarith)
  have h1u : 0<1-u := by linarith [hU.2]
  have hg1 : 1<gReal u := by
    exact (lt_div_iff₀ h1u).mpr (by linarith [hu.1])
  have hm : 0<u*qReal u := mul_pos hu.1 hq0
  have hw0 : 0<wReal u := div_pos (add_pos hu.1 hq0) (by linarith)
  have hw1 : wReal u<1 := by
    apply (div_lt_iff₀ (by linarith : 0<1+u*qReal u)).mpr
    nlinarith [mul_pos h1u (sub_pos.mpr hq1)]
  exact ⟨hh,hd0,hd1,hq0,hq1,hg1,hw0,hw1⟩

theorem complex_parameter_germs
    {c u : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Set.Ioo 0 c) :
    AnalyticAt ℂ wC u ∧ AnalyticAt ℂ qC u ∧ AnalyticAt ℂ gC u ∧
    AnalyticAt ℂ Ucomplex u ∧ ‖wC u‖<1 ∧ ‖qC u‖<1 := by
  obtain ⟨hh,hd0,hd1,hq0,hq1,hg1,hw0,hw1⟩ := real_interior_parameters hc hc1 hu
  have h₁u : (1:ℂ)-(u:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
    linarith [hu.2,hc.2]
  have Hca : AnalyticAt ℂ HC (u:ℂ) := by
    unfold HC
    exact ((analyticAt_const (v:=(4:ℂ))).mul (analyticAt_id.pow _)).div
      ((analyticAt_const.sub analyticAt_id).pow _) (pow_ne_zero _ h₁u)
  have dCa : AnalyticAt ℂ dC (u:ℂ) := by
    have hslit : 1-HC u∈Complex.slitPlane := by
      simp [HC_real,Complex.mem_slitPlane_iff,sub_pos.mpr hh]
    have hS := (Complex.analyticOnNhd_iff_differentiableOn Complex.isOpen_slitPlane).mpr
      Complex.differentiableOn_sqrt
    have hi : AnalyticAt ℂ (fun x : ℂ ↦ 1-HC x) (u:ℂ) :=
      (analyticAt_const (v:=(1:ℂ))).sub Hca
    exact AnalyticAt.comp (g:=Complex.sqrt) (f:=fun x : ℂ ↦ 1-HC x)
      (x:=(u:ℂ)) (hS (1-HC u) hslit) hi
  have hD : (1:ℂ)+dC u≠0 := by
    rw [dC_real hh.le,← Complex.ofReal_one,← Complex.ofReal_add,Complex.ofReal_ne_zero]
    linarith
  have qCa : AnalyticAt ℂ qC (u:ℂ) :=
    (analyticAt_const.sub dCa).div (analyticAt_const.add dCa) hD
  have gCa : AnalyticAt ℂ gC (u:ℂ) :=
    (analyticAt_const.add qCa).div (analyticAt_const.sub analyticAt_id) h₁u
  have hW : (1:ℂ)+(u:ℂ)*qC u≠0 := by
    rw [qC_real hh.le,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.ofReal_ne_zero]
    linarith [mul_pos hu.1 hq0]
  have wCa : AnalyticAt ℂ wC (u:ℂ) :=
    (analyticAt_id.add qCa).div (analyticAt_const.add (analyticAt_id.mul qCa)) hW
  have hQ : (1:ℂ)-qC u≠0 := by
    rw [qC_real hh.le,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
    linarith
  have UCa : AnalyticAt ℂ Ucomplex (u:ℂ) :=
    (analyticAt_id.add qCa).div ((analyticAt_const.sub analyticAt_id).mul
      (analyticAt_const.sub qCa)) (mul_ne_zero h₁u hQ)
  refine ⟨wCa,qCa,gCa,UCa,?_,?_⟩
  · simpa [wC_real hh.le,Real.norm_eq_abs,abs_of_pos hw0] using hw1
  · simpa [qC_real hh.le,Real.norm_eq_abs,abs_of_pos hq0] using hq1



noncomputable def Dcomplex (u : ℂ) : ℂ :=
  lambertMasked (fun _ ↦ True) wC qC gC u-(1+u)*Ucomplex u
noncomputable def Ncomplex (u : ℂ) : ℂ := -(1-u)*Ucomplex u
noncomputable def Dreal (u : ℝ) : ℝ := (Dcomplex u).re

theorem Dcomplex_meromorphicAt
    {c u : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Set.Ioo 0 c) : MeromorphicAt Dcomplex (u:ℂ) := by
  obtain ⟨hw,hq,hg,hU,hw1,hq1⟩ := complex_parameter_germs hc hc1 hu
  exact (lambertMasked_meromorphicAt hw hq hg hw1 hq1 (fun _ ↦ True)).fun_sub
    (((analyticAt_const (v:=(1:ℂ))).add analyticAt_id).mul hU).meromorphicAt

theorem Dcomplex_analyticAt
    {c u : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Set.Ioo 0 c) (hden : ∀ k : ℕ, gReal u*qReal u^k ≠ 1) :
    AnalyticAt ℂ Dcomplex (u:ℂ) := by
  obtain ⟨hw,hq,hg,hU,hw1,hq1⟩ := complex_parameter_germs hc hc1 hu
  have hu1 := (real_interior_parameters hc hc1 hu).1.le
  have hdenC (k : ℕ) : 1-gC (u:ℂ)*qC (u:ℂ)^k ≠ 0 := by
    rw [gC_real hu1,qC_real hu1,← Complex.ofReal_pow,← Complex.ofReal_mul,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
    exact sub_ne_zero.mpr (Ne.symm (hden k))
  exact (lambertMasked_analyticAt hw hq hg hw1 hq1 (fun _ ↦ True)
    (fun k _ ↦ hdenC k)).sub (((analyticAt_const (v:=(1:ℂ))).add analyticAt_id).mul hU)

theorem Ucomplex_real {u : ℝ} (hu : H u ≤ 1) :
    Ucomplex (u:ℂ) = ((u+qReal u)/((1-u)*(1-qReal u)) : ℝ) := by
  simp [Ucomplex,qC_real hu]

theorem Ncomplex_analyticAt_nonzero
    {c u : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Set.Ioo 0 c) :
    AnalyticAt ℂ Ncomplex (u:ℂ) ∧ Ncomplex u ≠ 0 := by
  obtain ⟨_,_,_,hU,_,_⟩ := complex_parameter_germs hc hc1 hu
  obtain ⟨hH,_,_,hq0,hq1,_,_,_⟩ := real_interior_parameters hc hc1 hu
  have h1u : 0<1-u := by linarith [hu.2,hc.2]
  have hU0 : 0<(u+qReal u)/((1-u)*(1-qReal u)) :=
    div_pos (add_pos hu.1 hq0) (mul_pos h1u (sub_pos.mpr hq1))
  refine ⟨(((analyticAt_const (v:=(1:ℂ))).sub analyticAt_id).neg).mul hU,?_⟩
  unfold Ncomplex
  rw [Ucomplex_real hH.le,← Complex.ofReal_one,← Complex.ofReal_sub,
    ← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_ne_zero]
  exact mul_ne_zero (neg_ne_zero.mpr h1u.ne') hU0.ne'

theorem Dcomplex_eq_Dreal
    {c u : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Set.Ioo 0 c) :
    Dcomplex u=(Dreal u : ℂ) := by
  obtain ⟨hw,hq,hg,_hU,hw1,hq1⟩ := complex_parameter_germs hc hc1 hu
  have hHu := (real_interior_parameters hc hc1 hu).1.le
  obtain ⟨_,_,_,hS,_⟩ := lambertLocalDecomp hw hq hg hw1 hq1 (fun _ ↦ True)
  have hs : Summable (fun k ↦ lambertTerm wC qC gC k u) := by simpa using hS.self_of_nhds
  have him (k : ℕ) : (lambertTerm wC qC gC k u).im=0 := by
    unfold lambertTerm
    rw [wC_real hHu,qC_real hHu,gC_real hHu,← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div]
    exact Complex.ofReal_im _
  have hL : (lambertMasked (fun _ ↦ True) wC qC gC u).im=0 := by
    unfold lambertMasked
    simp only [if_true]
    change Complex.imCLM (∑' k, lambertTerm wC qC gC k u)=0
    rw [Complex.imCLM.map_tsum hs]
    simp [him]
  apply Complex.ext
  · simp [Dreal]
  simp only [Complex.ofReal_im,Dcomplex,Complex.sub_im,hL]
  rw [Ucomplex_real hHu,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,
    Complex.ofReal_im,sub_zero]



theorem real_complex_lambert_term
    {u : ℝ} (hu : H u ≤ 1) (k : ℕ) :
    lambertTerm wC qC gC k u =
      ((wReal u^(k+1)/(1-gReal u*qReal u^k)) : ℝ) := by
  simp [lambertTerm,wC_real hu,qC_real hu,gC_real hu]

theorem realpart_continuousAt_on_line {f : ℂ → ℂ} {a : ℝ} (h : AnalyticAt ℂ f (a:ℂ)) :
    ContinuousAt (fun x : ℝ ↦ (f (x:ℂ)).re) a :=
  Complex.continuous_re.continuousAt.comp
    (h.continuousAt.comp Complex.continuous_ofReal.continuousAt)

theorem lambert_actual_sided_limits
    {c : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (p : ℕ → ℝ) (hp : StrictMono p)
    (hpr : ∀ n, p n∈Set.Ioo 0 c ∧ gReal (p n)*qReal (p n)^(n+1)=1)
    (hm : ∀ n : ℕ, StrictMonoOn (fun x ↦ gReal x*qReal x^(n+1)) (Set.Icc 0 c)) :
    ∀ n, Tendsto Dreal (𝓝[<] (p n)) atTop ∧ Tendsto Dreal (𝓝[>] (p n)) atBot := by
  intro n
  let a := p n
  let k := n+1
  have ha : a∈Set.Ioo 0 c := (hpr n).1
  have hI (x : ℝ) (hx : x∈Set.Ioo 0 c) : x∈Set.Icc 0 c := ⟨hx.1.le,hx.2.le⟩
  obtain ⟨hw,hq,hg,hU,hw1,hq1⟩ := complex_parameter_germs hc hc1 ha
  obtain ⟨hha,_,_,_,_,hga,hwa,_⟩ := real_interior_parameters hc hc1 ha
  have hk0 (j : ℕ) (hj : j≠k) : 1-gC (a:ℂ)*qC (a:ℂ)^j ≠ 0 := by
    rw [gC_real hha.le,qC_real hha.le,← Complex.ofReal_pow,← Complex.ofReal_mul,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
    apply sub_ne_zero.mpr
    intro hz
    cases j with
    | zero =>
      simp only [pow_zero,mul_one] at hz
      exact hga.ne hz
    | succ j =>
      have heq : p j=a := (hm j).injOn (hI _ (hpr j).1) (hI _ ha)
        ((hpr j).2.trans hz)
      exact hj (congrArg (·+1) (hp.injective heq))
  let A : ℝ → ℝ := fun x ↦ (1-gC (x:ℂ)*qC (x:ℂ)^k).re
  let C : ℝ → ℝ := fun x ↦ (wC (x:ℂ)^(k+1)).re
  let B : ℝ → ℝ := fun x ↦
    (lambertMasked (·≠k) wC qC gC (x:ℂ)-(1+(x:ℂ))*Ucomplex (x:ℂ)).re
  have hA : ContinuousAt A a := realpart_continuousAt_on_line
    ((analyticAt_const (v:=(1:ℂ))).sub (hg.mul (hq.pow _)))
  have hC : ContinuousAt C a := realpart_continuousAt_on_line (hw.pow _)
  have hB : ContinuousAt B a := realpart_continuousAt_on_line
    ((lambertMasked_analyticAt hw hq hg hw1 hq1 (·≠k) hk0).sub
      (((analyticAt_const (v:=(1:ℂ))).add analyticAt_id).mul hU))
  have hAx (x : ℝ) (hx : x∈Set.Ioo 0 c) : A x=1-gReal x*qReal x^k := by
    have hHx := (real_interior_parameters hc hc1 hx).1.le
    simp [A,gC_real hHx,qC_real hHx,← Complex.ofReal_pow,← Complex.ofReal_one]
  have hCx (x : ℝ) (hx : x∈Set.Ioo 0 c) : C x=wReal x^(k+1) := by
    have hHx := (real_interior_parameters hc hc1 hx).1.le
    simp [C,wC_real hHx,← Complex.ofReal_pow]
  have hA0 : A a=0 := by rw [hAx _ ha,(hpr n).2,sub_self]
  have hC0 : 0<C a := by rw [hCx _ ha]; exact pow_pos hwa _
  have hIoo : ∀ᶠ x in 𝓝 a, x∈Set.Ioo 0 c := Ioo_mem_nhds ha.1 ha.2
  have hleft : ∀ᶠ x in 𝓝[<] a, 0<A x := by
    filter_upwards [hIoo.filter_mono (nhdsWithin_le_nhds : 𝓝[<] a≤𝓝 a),
      (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] a, x∈Set.Iio a)] with x hx hxa
    rw [hAx _ hx]
    apply sub_pos.mpr
    exact (hm n (hI _ hx) (hI _ ha) hxa).trans_le (hpr n).2.le
  have hright : ∀ᶠ x in 𝓝[>] a, A x<0 := by
    filter_upwards [hIoo.filter_mono (nhdsWithin_le_nhds : 𝓝[>] a≤𝓝 a),
      (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] a, x∈Set.Ioi a)] with x hx hxa
    rw [hAx _ hx]
    apply sub_neg.mpr
    exact (hpr n).2.ge.trans_lt (hm n (hI _ ha) (hI _ hx) hxa)
  have hE := lambert_split_one_at hw hq hg hw1 hq1 k
  have hEreal := Complex.continuous_ofReal.continuousAt.tendsto.eventually hE
  have heq : (fun x ↦ B x+C x/A x) =ᶠ[𝓝 a] Dreal := by
    filter_upwards [hIoo,hEreal] with x hx he
    rw [hCx _ hx,hAx _ hx]
    have hHx := (real_interior_parameters hc hc1 hx).1.le
    unfold B Dreal Dcomplex
    rw [← he]
    simp only [Complex.sub_re, Complex.add_re]
    rw [real_complex_lambert_term hHx,Complex.ofReal_re]
    ring
  exact one_positive_numerator_reciprocal_side_limits hA hB hC hA0 hC0 hleft hright
    (heq.filter_mono nhdsWithin_le_nhds) (heq.filter_mono nhdsWithin_le_nhds)



theorem no_resonance_between
    {c : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (p : ℕ → ℝ) (hp : StrictMono p)
    (hpr : ∀ n, p n∈Set.Ioo 0 c ∧ gReal (p n)*qReal (p n)^(n+1)=1)
    (hm : ∀ n : ℕ, StrictMonoOn (fun x ↦ gReal x*qReal x^(n+1)) (Set.Icc 0 c))
    {i : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (p i) (p (i+1))) :
    x ∈ Set.Ioo 0 c ∧ ∀ k : ℕ, gReal x*qReal x^k ≠ 1 := by
  have hxo : x∈Set.Ioo 0 c := ⟨(hpr i).1.1.trans hx.1,hx.2.trans (hpr (i+1)).1.2⟩
  refine ⟨hxo,?_⟩
  intro k
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (real_interior_parameters hc hc1 hxo).2.2.2.2.2.1.ne'
  | succ k =>
    intro h
    have hk := (hpr k).1
    have he : p k = x := (hm k).injOn ⟨hk.1.le,hk.2.le⟩ ⟨hxo.1.le,hxo.2.le⟩
      ((hpr k).2.trans h.symm)
    by_cases hki : k ≤ i
    · exact not_lt_of_ge (he ▸ hp.monotone hki) hx.1
    · have hik : i+1≤k := by omega
      exact not_lt_of_ge (he ▸ hp.monotone hik) hx.2

noncomputable def lambertModel (u : ℂ) : ℂ := 1+Ncomplex u/Dcomplex u

theorem denominator_nonzero_witness_between
    {a b : ℝ} (hab : a<b) {D : ℝ → ℝ} (h : Tendsto D (𝓝[>] a) atBot) :
    ∃ x∈Set.Ioo a b, D x≠0 := by
  have he := (eventually_lt_nhds hab).filter_mono (nhdsWithin_le_nhds : 𝓝[>] a≤𝓝 a)
  have hxa : ∀ᶠ x in 𝓝[>] a, a<x := eventually_mem_nhdsWithin
  obtain ⟨x,ha,hb,hD⟩ := (hxa.and (he.and (h.eventually_lt_atBot 0))).exists
  exact ⟨x,⟨ha,hb⟩,hD.ne⟩

theorem lambert_model_infinitely_many_poles :
    ∃ c : ℝ, c∈Set.Ioo 0 ((1:ℝ)/2) ∧ H c=1 ∧
      MeromorphicOn lambertModel (Complex.ofReal '' Set.Ioo 0 c) ∧
      ∃ v : ℕ → ℝ, StrictMono v ∧
        ∀ n, v n∈Set.Ioo 0 c ∧
          ∃ i : ℤ, i<0 ∧ meromorphicOrderAt lambertModel (v n:ℂ)=↑i := by
  obtain ⟨c,hc,hc1,p,hp,hpr,hm⟩ := a165542_resonances
  have hM : MeromorphicOn Dcomplex (Complex.ofReal '' Set.Ioo 0 c) := by
    rintro _ ⟨x,hx,rfl⟩
    exact Dcomplex_meromorphicAt hc hc1 hx
  have hF : MeromorphicOn lambertModel (Complex.ofReal '' Set.Ioo 0 c) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (analyticAt_const (v:=(1:ℂ))).meromorphicAt.fun_add
      (((Ncomplex_analyticAt_nonzero hc hc1 hx).1.meromorphicAt).fun_div
        (Dcomplex_meromorphicAt hc hc1 hx))
  refine ⟨c,hc,hc1,hF,?_⟩
  have hU : IsPreconnected (Complex.ofReal '' Set.Ioo 0 c) :=
    isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn
  have hLim := lambert_actual_sided_limits hc hc1 p hp hpr hm
  have hAna {n : ℕ} {x : ℝ} (hx : x∈Set.Ioo (p n) (p (n+1))) :
      x∈Set.Ioo 0 c ∧ AnalyticAt ℂ Dcomplex (x:ℂ) := by
    obtain ⟨hx0,hden⟩ := no_resonance_between hc hc1 p hp hpr hm hx
    exact ⟨hx0,Dcomplex_analyticAt hc hc1 hx0 hden⟩
  have hCont (n : ℕ) : ContinuousOn Dreal (Set.Ioo (p n) (p (n+1))) :=
    fun x hx ↦ (realpart_continuousAt_on_line (hAna hx).2).continuousWithinAt
  obtain ⟨v,hv,hvi⟩ := infinite_interlacing_zeros p hp hCont (fun n ↦ (hLim n).2)
    (fun n ↦ (hLim (n+1)).1)
  obtain ⟨b,hbgap,hbD⟩ := denominator_nonzero_witness_between (hp (Nat.lt_succ_self 0)) (hLim 0).2
  obtain ⟨hb,hbA⟩ := hAna hbgap
  have hb0 : Dcomplex b ≠ 0 := by
    rw [Dcomplex_eq_Dreal hc hc1 hb,Complex.ofReal_ne_zero]
    exact hbD
  have hbOrder : meromorphicOrderAt Dcomplex (b:ℂ) ≠ ⊤ := by
    simp [hbA.meromorphicOrderAt_eq,hbA.analyticOrderAt_eq_zero.mpr hb0]
  refine ⟨v,hv,?_⟩
  intro n
  obtain ⟨hvx,hvD⟩ := hAna (hvi n).1
  obtain ⟨hNv,hN0⟩ := Ncomplex_analyticAt_nonzero hc hc1 hvx
  have hv0 : Dcomplex (v n:ℂ) = 0 := by
    rw [Dcomplex_eq_Dreal hc hc1 hvx,(hvi n).2,Complex.ofReal_zero]
  have hvgerm : ¬ Dcomplex =ᶠ[𝓝[≠] (v n:ℂ)] 0 := by
    intro h
    have hUmem : (v n:ℂ) ∈ Complex.ofReal '' Set.Ioo 0 c := ⟨_,hvx,rfl⟩
    have hBmem : (b:ℂ) ∈ Complex.ofReal '' Set.Ioo 0 c := ⟨_,hb,rfl⟩
    exact (hM.meromorphicOrderAt_ne_top_of_isPreconnected hU hBmem hUmem hbOrder)
      (meromorphicOrderAt_eq_top_iff.mpr h)
  exact ⟨hvx,quotient_true_pole_of_denominator_root hNv hvD hN0 hv0 hvgerm⟩



noncomputable def tReal (u : ℝ) : ℝ := u*(1-u)
noncomputable def uInverse (t : ℂ) : ℂ := (1-Complex.sqrt (1-4*t))/2
noncomputable def lambertModelT : ℂ → ℂ := lambertModel ∘ uInverse

theorem tReal_strictMono : StrictMonoOn tReal (Set.Icc 0 ((1:ℝ)/2)) := by
  intro a ha b hb hab
  have h : 0 < 1-a-b := by linarith [ha.2,hb.2]
  unfold tReal
  nlinarith [mul_pos (sub_pos.mpr hab) h]

theorem inverse_u_of_t_real {u : ℝ} (hu : u < 1/2) :
    uInverse (tReal u : ℂ) = (u:ℂ) := by
  have h : (1:ℝ)-4*tReal u=(1-2*u)^2 := by unfold tReal; ring
  have he : (1:ℂ)-4*(tReal u:ℂ) = (((1-2*u)^2 : ℝ):ℂ) := by
    push_cast [← h]
    rfl
  have hn : (0:ℂ)≤((((1-2*u)^2 : ℝ)):ℂ) := Complex.zero_le_real.mpr (sq_nonneg _)
  unfold uInverse
  rw [he,Complex.sqrt_of_nonneg hn,Complex.ofReal_re,Real.sqrt_sq (by linarith : 0≤1-2*u)]
  push_cast
  ring

theorem inverse_u_germ {t : ℝ} (ht : t < 1/4) :
    AnalyticAt ℂ uInverse (t:ℂ) ∧ deriv uInverse (t:ℂ) ≠ 0 := by
  have hcast : (1:ℂ)-4*(t:ℂ) = (((1-4*t):ℝ):ℂ) := by push_cast; rfl
  have hloc : (1:ℂ)-4*(t:ℂ) ∈ Complex.slitPlane := by
    rw [hcast,Complex.ofReal_mem_slitPlane]
    linarith
  have hpos : ((1:ℂ)-4*(t:ℂ)) ≠ 0 := by
    rw [hcast,Complex.ofReal_ne_zero]
    linarith
  let I : ℂ → ℂ := fun z ↦ 1-4*z
  have hI : AnalyticAt ℂ I (t:ℂ) :=
    (analyticAt_const (v:=(1:ℂ))).sub ((analyticAt_const (v:=(4:ℂ))).mul analyticAt_id)
  have hsA := ((Complex.analyticOnNhd_iff_differentiableOn Complex.isOpen_slitPlane).mpr
    Complex.differentiableOn_sqrt) _ hloc
  have hsI : AnalyticAt ℂ (fun x ↦ Complex.sqrt (I x)) (t:ℂ) :=
    AnalyticAt.comp (g:=Complex.sqrt) (f:=I) (x:=(t:ℂ)) hsA hI
  have hA : AnalyticAt ℂ uInverse (t:ℂ) :=
    ((analyticAt_const (v:=(1:ℂ))).sub hsI).div (analyticAt_const (v:=(2:ℂ))) (by norm_num)
  refine ⟨hA,?_⟩
  have hi' : HasDerivAt I (-4) (t:ℂ) := by
    unfold I
    convert (hasDerivAt_const (t:ℂ) (1:ℂ)).sub ((hasDerivAt_id (t:ℂ)).const_mul (4:ℂ)) using 1 <;>
      first | rfl | ring
  have hsi := (Complex.hasDerivAt_sqrt hloc).comp (t:ℂ) hi'
  have hfinal := ((hasDerivAt_const (t:ℂ) (1:ℂ)).sub hsi).div_const (2:ℂ)
  have he : HasDerivAt uInverse
      (((1:ℂ)-4*(t:ℂ))^(-1/2:ℂ)) (t:ℂ) := by
    convert hfinal using 1 <;> first | rfl | ring
  rw [he.deriv]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl hpos)

theorem lambert_model_T_not_poly_ode :
    ∃ c : ℝ, c∈Set.Ioo 0 ((1:ℝ)/2) ∧ H c=1 ∧
      ∀ b ∈ (fun u : ℝ ↦ (tReal u : ℂ)) '' Set.Ioo 0 c,
      ¬ ∃ (r : ℕ) (P : ℕ → Polynomial ℂ), P r ≠ 0 ∧
        (fun z ↦ ∑ j ∈ Finset.range (r+1), (P j).eval z * ((deriv^[j]) lambertModelT z))
          =ᶠ[𝓝[≠] b] 0 := by
  obtain ⟨c,hc,hc1,hModel,v,hv,hvp⟩ := lambert_model_infinitely_many_poles
  let S := (fun u : ℝ ↦ (tReal u : ℂ)) '' Set.Ioo 0 c
  have hu (u : ℝ) (hu : u∈Set.Ioo 0 c) : uInverse (tReal u:ℂ)=(u:ℂ) :=
    inverse_u_of_t_real (hu.2.trans hc.2)
  have hltq (u : ℝ) (hu : u∈Set.Ioo 0 c) : tReal u < 1/4 := by
    have h0 : 0 < 1-2*u := by linarith [hu.2,hc.2]
    unfold tReal
    nlinarith [sq_pos_of_pos h0]
  have hs : IsPreconnected S := by
    apply isPreconnected_Ioo.image
    exact (Complex.continuous_ofReal.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
  have hM : MeromorphicOn lambertModelT S := by
    rintro _ ⟨u,hu0,rfl⟩
    have ha := (inverse_u_germ (hltq u hu0)).1
    apply MeromorphicAt.comp_analyticAt _ ha
    rw [hu u hu0]
    exact hModel _ ⟨u,hu0,rfl⟩
  have hInf : Set.Infinite {z | z∈S ∧ ∃ i : ℤ, i<0 ∧ meromorphicOrderAt lambertModelT z=↑i} := by
    let f : ℕ → ℂ := fun n ↦ (tReal (v n):ℂ)
    have hfi : Function.Injective f := by
      intro a b he
      have he1 := Complex.ofReal_injective he
      have hmem (n : ℕ) : v n ∈ Set.Icc 0 ((1:ℝ)/2) :=
        ⟨(hvp n).1.1.le,((hvp n).1.2.trans hc.2).le⟩
      exact hv.injective (tReal_strictMono.injOn (hmem a) (hmem b) he1)
    apply Set.infinite_of_injective_forall_mem hfi
    intro n
    obtain ⟨hm,i,hi,he⟩ := hvp n
    refine ⟨⟨v n,hm,rfl⟩,i,hi,?_⟩
    obtain ⟨ha,hd⟩ := inverse_u_germ (hltq (v n) hm)
    change meromorphicOrderAt (lambertModel ∘ uInverse) (tReal (v n):ℂ)=_
    rwa [meromorphicOrderAt_comp_of_deriv_ne_zero ha hd,hu _ hm]
  exact ⟨c,hc,hc1,fun b hb ↦ not_poly_ode_of_infinite_poles hs hM hb hInf⟩


end A165542Analytic

namespace A165542Scalar
open Filter
open scoped Topology

theorem analytic_dilation_kernel_trivial
    {H : ℂ → ℂ} {q η : ℂ}
    (ha : AnalyticAt ℂ H 0) (hn : ∀ n : ℕ, η*q^n≠1)
    (hH : H =ᶠ[𝓝 0] (fun w ↦ η*H (q*w))) :
    H =ᶠ[𝓝 0] 0 := by
  cases he : analyticOrderAt H 0 with
  | top => exact analyticOrderAt_eq_top.mp he
  | coe n =>
    obtain ⟨G,haG,hG0,hG⟩ := ha.analyticOrderAt_eq_natCast.mp he
    have heG : (fun w ↦ w^n*G w) =ᶠ[𝓝 (0:ℂ)] H := by
      filter_upwards [hG] with z hz
      simpa only [sub_zero,smul_eq_mul] using hz.symm
    have hQ : Tendsto (fun w : ℂ ↦ q*w) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ ↦ q*w) := by fun_prop
      have ht : Tendsto (fun w : ℂ ↦ q*w) (𝓝 0) (𝓝 (q*0)) :=
        hc.continuousAt.tendsto (x:=0)
      rwa [mul_zero] at ht
    have hGq := hQ.eventually heG
    have hE : G =ᶠ[𝓝[≠] (0:ℂ)] (fun w ↦ η*q^n*G (q*w)) := by
      filter_upwards [heG.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0),
        hH.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0),
        hGq.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0),
        (eventually_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] (0:ℂ), w∈({0} : Set ℂ)ᶜ)]
        with w hw₀ hw₁ hw₂ hw
      apply mul_left_cancel₀ (pow_ne_zero n hw)
      calc
        w^n*G w = H w := hw₀
        _ = η*H (q*w) := hw₁
        _ = η*((q*w)^n*G (q*w)) := by rw [← hw₂]
        _ = w^n*(η*q^n*G (q*w)) := by rw [mul_pow]; ring
    have hC : ContinuousAt (fun w : ℂ ↦ η*q^n*G (q*w)) 0 := by
      apply ContinuousAt.const_mul
      exact haG.continuousAt.comp_of_eq (continuous_const.mul continuous_id).continuousAt (by simp)
    have heq := (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE haG.continuousAt hC).mp hE
    have hzero : G 0 = η*q^n*G 0 := by simpa only [mul_zero] using heq.self_of_nhds
    have hh : η*q^n=1 := mul_right_cancel₀ hG0 (by simpa only [one_mul] using hzero.symm)
    exact False.elim (hn n hh)

end A165542Scalar


namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

noncomputable def seedLambert (q η z : ℂ) : ℂ := ∑' n : ℕ, z^(n+1)/(1-η*q^(n+1))

theorem seedLambert_summable {q η z : ℂ} (hq : ‖q‖<1) (hz : ‖z‖<1) :
    Summable (fun n : ℕ ↦ z^(n+1)/(1-η*q^(n+1))) := by
  have hid : AnalyticAt ℂ (fun v : ℂ ↦ v) z := analyticAt_id
  have hq' : AnalyticAt ℂ (fun _ : ℂ ↦ q) z := analyticAt_const
  have hg' : AnalyticAt ℂ (fun _ : ℂ ↦ η*q) z := analyticAt_const
  obtain ⟨_,_,_,hS,_⟩ := lambertLocalDecomp hid hq' hg' hz hq (fun _ ↦ True)
  simpa [lambertTerm,pow_succ',mul_assoc] using hS.self_of_nhds

theorem seedLambert_analyticAt {q η z : ℂ} (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hden : ∀ n : ℕ, 1-η*q^(n+1)≠0) :
    AnalyticAt ℂ (seedLambert q η) z := by
  have h := lambertMasked_analyticAt (w:=id) (q:=fun _ : ℂ => q) (g:=fun _ : ℂ => η*q)
    (a:=z) analyticAt_id analyticAt_const analyticAt_const hz hq (fun _ ↦ True)
    (fun k _ ↦ by simpa [pow_succ',mul_assoc] using hden k)
  convert h using 1
  funext w
  simp [seedLambert,lambertMasked,lambertTerm,pow_succ',mul_assoc]

theorem seedLambert_dilation {q η z : ℂ} (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hden : ∀ n : ℕ, 1-η*q^(n+1)≠0) :
    seedLambert q η z-η*seedLambert q η (q*z) = z/(1-z) := by
  have hqz : ‖q*z‖<1 := by
    rw [norm_mul]
    have h := mul_le_mul_of_nonneg_right hq.le (norm_nonneg z)
    rw [one_mul] at h
    exact h.trans_lt hz
  have h1 := seedLambert_summable (η:=η) hq hz
  have h2 := (seedLambert_summable (η:=η) hq hqz).mul_left η
  unfold seedLambert
  rw [← tsum_mul_left,← h1.tsum_sub h2]
  calc
    (∑' n : ℕ, (z^(n+1)/(1-η*q^(n+1)) -
        η*((q*z)^(n+1)/(1-η*q^(n+1))))) = ∑' n : ℕ, z^(n+1) := by
      apply tsum_congr
      intro n
      rw [mul_pow]
      field_simp [hden n]
    _ = z/(1-z) := by simp [pow_succ',tsum_mul_left,tsum_geometric_of_norm_lt_one hz,div_eq_mul_inv]

noncomputable def seedCandidate (q η aOne aInf aV : ℂ) (z : ℂ) : ℂ :=
  aOne*z/(q-z)-(aV/η)*z/(1-z)+(aInf+η*aOne+aV/η)*seedLambert q η z

noncomputable def seedForcing (q aOne aInf aV : ℂ) (z : ℂ) : ℂ :=
  aOne*z/(q-z)+aInf*z/(1-z)+aV*(q*z)/(1-q*z)

theorem seedCandidate_dilation
    {q η aOne aInf aV z : ℂ} (hq0 : q≠0) (hη : η≠0)
    (hq : ‖q‖<1) (hz : ‖z‖<1) (hneq : z≠q)
    (hden : ∀ n : ℕ, 1-η*q^(n+1)≠0) :
    seedCandidate q η aOne aInf aV z-η*seedCandidate q η aOne aInf aV (q*z) =
      seedForcing q aOne aInf aV z := by
  have hZ₁ : (1:ℂ)-z≠0 := by
    intro he
    have he' : z=1 := (sub_eq_zero.mp he).symm
    simp [he'] at hz
  have hQZ : q-q*z≠0 := by rw [← mul_one_sub]; exact mul_ne_zero hq0 hZ₁
  have hZQ : (1:ℂ)-q*z≠0 := by
    intro he
    have hN := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one,norm_mul] at hN
    have h₀ := mul_le_mul_of_nonneg_right hq.le (norm_nonneg z)
    rw [one_mul] at h₀
    exact (h₀.trans_lt hz).ne hN.symm
  have hdil := seedLambert_dilation hq hz hden
  unfold seedCandidate seedForcing
  have heQ : q-q*z=q*(1-z) := by ring
  have hrw : seedLambert q η z = η*seedLambert q η (q*z)+z/(1-z) := by
    have ht := sub_eq_iff_eq_add.mp hdil
    simpa only [add_comm] using ht
  rw [heQ,hrw]
  field_simp [hq0,hη,hZ₁,hZQ,sub_ne_zero.mpr (Ne.symm hneq)]
  ring

theorem seedCandidate_analyticAt
    {q η aOne aInf aV z : ℂ}
    (hq : ‖q‖<1) (hz : ‖z‖<1) (hzq : z≠q)
    (hden : ∀ n : ℕ, 1-η*q^(n+1)≠0) :
    AnalyticAt ℂ (seedCandidate q η aOne aInf aV) z := by
  have hz1 : (1:ℂ)-z≠0 := by
    intro h; have h' := (sub_eq_zero.mp h).symm; simp [h'] at hz
  have hid : AnalyticAt ℂ (fun z : ℂ ↦ z) z := analyticAt_id
  have hA := ((analyticAt_const (v:=aOne)).mul hid).div
    ((analyticAt_const (v:=q)).sub hid) (sub_ne_zero.mpr (Ne.symm hzq))
  have hB := ((analyticAt_const (v:=aV/η)).mul hid).div
    ((analyticAt_const (v:=(1:ℂ))).sub hid) hz1
  have hC := ((analyticAt_const (v:=aInf+η*aOne+aV/η)).mul (seedLambert_analyticAt hq hz hden))
  exact (hA.sub hB).add hC

theorem seedCandidate_meromorphicAt
    {q η aOne aInf aV z : ℂ} (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hden : ∀ n : ℕ, 1-η*q^(n+1)≠0) :
    MeromorphicAt (seedCandidate q η aOne aInf aV) z := by
  have hid : AnalyticAt ℂ (fun z : ℂ ↦ z) z := analyticAt_id
  have hA := ((analyticAt_const (v:=aOne)).mul hid).meromorphicAt.fun_div
    ((analyticAt_const (v:=q)).sub hid).meromorphicAt
  have hB := ((analyticAt_const (v:=aV/η)).mul hid).meromorphicAt.fun_div
    ((analyticAt_const (v:=(1:ℂ))).sub hid).meromorphicAt
  have hC := ((analyticAt_const (v:=aInf+η*aOne+aV/η)).mul (seedLambert_analyticAt hq hz hden)).meromorphicAt
  exact (hA.fun_sub hB).fun_add hC

theorem seed_unique_germ {W : ℂ → ℂ} {q η aOne aInf aV : ℂ}
    (hW : AnalyticAt ℂ W 0) (hq0 : q≠0) (hη : η≠0) (hq : ‖q‖<1)
    (hn : ∀ n : ℕ, η*q^n≠1)
    (heq : (fun z ↦ W z-η*W (q*z)) =ᶠ[𝓝 0] seedForcing q aOne aInf aV) :
    W =ᶠ[𝓝 0] seedCandidate q η aOne aInf aV := by
  let G := seedCandidate q η aOne aInf aV
  have hden : ∀ n : ℕ, 1-η*q^(n+1)≠0 :=
    fun n ↦ sub_ne_zero.mpr (Ne.symm (hn (n+1)))
  have hG : AnalyticAt ℂ G 0 := seedCandidate_analyticAt hq (by simp) (Ne.symm hq0) hden
  have hnear : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖<1 := by
    have h : 0 ∈ { z : ℂ | ‖z‖<1 } := by simp
    exact (isOpen_lt continuous_norm continuous_const).mem_nhds h
  have hnearq : ∀ᶠ z in 𝓝 (0:ℂ), z≠q := eventually_ne_nhds (Ne.symm hq0)
  have hDiff : (W-G) =ᶠ[𝓝 0] (fun z ↦ η*(W-G) (q*z)) := by
    filter_upwards [hnear,hnearq,heq] with z hz hneq hw
    have hg := seedCandidate_dilation (aOne:=aOne) (aInf:=aInf) (aV:=aV) hq0 hη hq hz hneq hden
    change W z-G z=η*(W (q*z)-G (q*z))
    change W z-η*W (q*z)=_ at hw
    change G z-η*G (q*z)=_ at hg
    linear_combination hw-hg
  have h := analytic_dilation_kernel_trivial (hW.sub hG) hn hDiff
  filter_upwards [h] with z hz
  exact sub_eq_zero.mp hz

end A165542Scalar

namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

theorem seed_value_from_meromorphic_continuation
    {W : ℂ → ℂ} {q η aOne aInf aV z : ℂ} {S : Set ℂ}
    (hS : IsPreconnected S) (h0 : (0:ℂ)∈S) (hzS : z∈S)
    (hSd : ∀ v∈S, ‖v‖<1)
    (hW : MeromorphicOn W S) (hW0 : AnalyticAt ℂ W 0) (hWz : AnalyticAt ℂ W z)
    (hq0 : q≠0) (hη : η≠0) (hq : ‖q‖<1) (hzq : z≠q)
    (hn : ∀ n : ℕ, η*q^n≠1)
    (heq : (fun v ↦ W v-η*W (q*v)) =ᶠ[𝓝 0] seedForcing q aOne aInf aV) :
    W z = seedCandidate q η aOne aInf aV z := by
  let G := seedCandidate q η aOne aInf aV
  have hden : ∀ n : ℕ, 1-η*q^(n+1)≠0 :=
    fun n ↦ sub_ne_zero.mpr (Ne.symm (hn (n+1)))
  have hg : MeromorphicOn G S := fun v hv ↦ seedCandidate_meromorphicAt hq (hSd v hv) hden
  let D : ℂ→ℂ := W-G
  have hd : MeromorphicOn D S := fun v hv ↦ (hW v hv).sub (hg v hv)
  have hzero : D=ᶠ[𝓝 0] 0 := by
    filter_upwards [seed_unique_germ hW0 hq0 hη hq hn heq] with v hv
    exact sub_eq_zero.mpr hv
  have htop : meromorphicOrderAt D 0=⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hzero.filter_mono nhdsWithin_le_nhds)
  have htopz : meromorphicOrderAt D z=⊤ := by
    by_contra h
    exact (hd.meromorphicOrderAt_ne_top_of_isPreconnected hS hzS h0 h) htop
  have hdz : ContinuousAt D z :=
    (hWz.sub (seedCandidate_analyticAt hq (hSd z hzS) hzq hden)).continuousAt
  have hz0 := (hdz.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp
    (meromorphicOrderAt_eq_top_iff.mp htopz)
  exact sub_eq_zero.mp hz0.self_of_nhds

end A165542Scalar

namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

noncomputable def rQ (u q : ℂ) := (u+q)/(u*(1+q))
noncomputable def sQ (u q : ℂ) := (1+u*q)/(u*(1+q))
noncomputable def vQ (u : ℂ) := 1/u
noncomputable def cQ (u : ℂ) := 1/(1-u)
noncomputable def etaQ (u q : ℂ) := (1+q)/((1-u)*q)
noncomputable def dQ (q : ℂ) := (1-q)/(1+q)
noncomputable def w0Q (u q : ℂ) := (u+q)/(1+u*q)
noncomputable def UQ (u q : ℂ) := (u+q)/((1-u)*(1-q))
noncomputable def zCoord (r s w : ℂ) := (r-s*w)/(1-w)
noncomputable def aOneQ (u q β : ℂ) := (1+β)*(1-q)*u/(1-u)
noncomputable def aInfQ (u q β : ℂ) := -β*(1-u)*(1-q)/(u*(1+q))
noncomputable def aVQ (u q β : ℂ) := (1+β/u)*(1-q)/(q*(1-u))

theorem real_q_relation {c u : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Set.Ioo 0 c) :
    u^2*(1+qReal u)^2=qReal u*(1-u)^3 := by
  obtain ⟨hh,hd0,_,_,_,_,_,_⟩ := real_interior_parameters hc hc1 hu
  have hu1 : (1:ℝ)-u≠0 := by linarith [hu.2,hc.2]
  have hd1 : (1:ℝ)+dReal u≠0 := by linarith
  have he : (dReal u)^2 = 1-4*u^2/(1-u)^3 := by
    unfold dReal
    rw [Real.sq_sqrt (sub_nonneg.mpr hh.le)]
    rfl
  have he' : (dReal u)^2*(1-u)^3=(1-u)^3-4*u^2 := by
    field_simp [hu1] at he
    linear_combination he
  unfold qReal
  field_simp [hd1]
  linear_combination he'

theorem q_relation_cast {c u : ℝ} (hc : c∈Set.Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Set.Ioo 0 c) :
    (u:ℂ)^2*(1+(qReal u:ℂ))^2=(qReal u:ℂ)*(1-(u:ℂ))^3 := by
  exact_mod_cast real_q_relation hc hc1 hu

theorem rQ_sQ_vQ_relations {u q : ℂ} (hu : u≠0) (hq : 1+q≠0) :
    rQ u q+sQ u q=(1+u)/u ∧
    rQ u q-1=q*(sQ u q-1) ∧
    sQ u q-vQ u=q*(rQ u q-vQ u) ∧
    (rQ u q-vQ u)*((1+q)*u)=u-1 ∧
    (rQ u q-1)*((1+q)*u)=q*(1-u) ∧
    rQ u q-sQ u q=-(1-u)*(1-q)/(u*(1+q)) := by
  unfold rQ sQ vQ
  constructor
  · field_simp [hu,hq]; ring
  constructor
  · field_simp [hu,hq]; ring
  constructor
  · field_simp [hu,hq]; ring
  constructor
  · field_simp [hu,hq]; ring
  constructor
  · field_simp [hu,hq]; ring
  · field_simp [hu,hq]; ring

theorem root_product {u q : ℂ} (hu : u≠0) (_h1u : 1-u≠0) (hq : 1+q≠0)
    (hrel : u^2*(1+q)^2=q*(1-u)^3) :
    (u*(1-u))*rQ u q*sQ u q=1 := by
  unfold rQ sQ
  field_simp [hu,hq]
  linear_combination -hrel

theorem fixed_pair {u q : ℂ} (hu : u≠0) (h1u : 1-u≠0) (hq : 1+q≠0)
    (hrel : u^2*(1+q)^2=q*(1-u)^3) :
    let t := u*(1-u)
    t*(rQ u q)^2-(1-u+t)*rQ u q+1=0 ∧
    t*(sQ u q)^2-(1-u+t)*sQ u q+1=0 := by
  dsimp
  have hs := (rQ_sQ_vQ_relations hu hq).1
  have hp := root_product hu h1u hq hrel
  have he : u*(1-u)*(rQ u q+sQ u q)=1-u+u*(1-u) := by
    rw [hs]
    field_simp [hu]
  constructor
  · linear_combination (rQ u q)*he-hp
  · linear_combination (sQ u q)*he-hp

theorem seed_coefficients_Q {u q β : ℂ}
    (hu : u≠0) (h1u : 1-u≠0) (hq : q≠0) (h1q : 1-q≠0) (hpq : 1+q≠0)
    (hrel : u^2*(1+q)^2=q*(1-u)^3) :
    aVQ u q β/etaQ u q=dQ q*(1+β/u) ∧
    aInfQ u q β+etaQ u q*aOneQ u q β+aVQ u q β/etaQ u q=dQ q*(1+β)/u := by
  have e₁ : aVQ u q β/etaQ u q=dQ q*(1+β/u) := by
    unfold aVQ etaQ dQ
    field_simp [hu,h1u,hq,hpq]
  have e₂ : etaQ u q*aOneQ u q β=dQ q*(1-u)*(1+β)/u := by
    unfold etaQ aOneQ dQ
    field_simp [hu,h1u,hq,hpq]
    linear_combination (1+β)*hrel
  refine ⟨e₁,?_⟩
  rw [e₁,e₂]
  unfold aInfQ dQ
  field_simp [hu,hpq]
  ring

theorem seed_w0_rationals {u q β : ℂ}
    (hu : u≠0) (h1u : 1-u≠0) (h1q : 1-q≠0) (hpq : 1+q≠0) (hw : 1+u*q≠0) :
    w0Q u q/(1-w0Q u q)=UQ u q ∧
    aOneQ u q β*w0Q u q/(q-w0Q u q)=-(1+β)*dQ q*UQ u q := by
  have hW₁ : 1-w0Q u q=(1-u)*(1-q)/(1+u*q) := by
    unfold w0Q
    field_simp [hw]
    ring
  have hW₂ : q-w0Q u q=-u*(1-q)*(1+q)/(1+u*q) := by
    apply (eq_div_iff hw).mpr
    unfold w0Q
    rw [sub_mul,div_mul_cancel₀ _ hw]
    ring
  constructor
  · rw [hW₁]
    unfold UQ w0Q
    field_simp [h1u,h1q,hw]
  · have hn : q-w0Q u q≠0 := by
      rw [hW₂]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu) h1q) hpq) hw
    apply (div_eq_iff hn).mpr
    rw [hW₂]
    unfold aOneQ w0Q dQ UQ
    field_simp [hu,h1u,h1q,hpq,hw]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem q_forcing_partialFractions {u q β w : ℂ}
    (hu : u≠0) (h1u : 1-u≠0) (hq : q≠0)
    (hpq : 1+q≠0) (hw1 : 1-w≠0) (hwq : q-w≠0) (hqw : 1-q*w≠0) :
    let z := zCoord (rQ u q) (sQ u q) w
    z*(1+β*z)*(z-rQ u q)/((z-1)*(z-vQ u)) =
      seedForcing q (aOneQ u q β) (aInfQ u q β) (aVQ u q β) w := by
  let z := zCoord (rQ u q) (sQ u q) w
  have hz1 : z-1=(q-w)*(1-u)/(u*(1+q)*(1-w)) := by
    unfold z zCoord rQ sQ
    field_simp [hu,hpq,hw1]
    ring
  have hzv : z-vQ u=(u-1)*(1-q*w)/(u*(1+q)*(1-w)) := by
    unfold z zCoord rQ sQ vQ
    field_simp [hu,hpq,hw1]
    ring
  have hzr : z-rQ u q=-(1-u)*(1-q)*w/(u*(1+q)*(1-w)) := by
    unfold z zCoord rQ sQ
    field_simp [hu,hpq,hw1]
    ring
  have hU : u-1≠0 := fun he ↦ h1u (sub_eq_zero.mpr ((sub_eq_zero.mp he).symm))
  change z*(1+β*z)*(z-rQ u q)/((z-1)*(z-vQ u)) = _
  rw [hz1,hzv,hzr]
  unfold z zCoord rQ sQ seedForcing aOneQ aInfQ aVQ
  field_simp [hu,h1u,hq,hpq,hw1,hwq,hqw,hU]
  ring

end A165542Scalar

namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

noncomputable def phiQ (u z : ℂ) := (1-(u*(1-u))*z)/(1-u-(u*(1-u))*z)

theorem phiQ_minus_root {u z r : ℂ}
    (hE : 1-u-(u*(1-u))*z≠0)
    (hr : u*(1-u)*r^2-(1-u+u*(1-u))*r+1=0) :
    phiQ u z-r=(u*(1-u))*(r-1)*(z-r)/(1-u-(u*(1-u))*z) := by
  unfold phiQ
  rw [div_sub' hE]
  congr 1
  linear_combination hr

theorem phiQ_minus_one {u z : ℂ} (hE : 1-u-(u*(1-u))*z≠0) :
    phiQ u z-1=u/(1-u-(u*(1-u))*z) := by
  unfold phiQ
  rw [div_sub_one hE]
  congr 1
  ring

theorem phiQ_minus_C {u z : ℂ} (h1u : 1-u≠0) (hE : 1-u-(u*(1-u))*z≠0) :
    phiQ u z-cQ u=(u*(1-u))*u*z/((1-u)*(1-u-(u*(1-u))*z)) := by
  unfold phiQ cQ
  rw [div_sub_div _ _ hE h1u, mul_comm (1-u-u*(1-u)*z) (1-u)]
  congr 1
  ring

theorem coord_cross {r s w : ℂ} (hw : 1-w≠0) :
    zCoord r s w-r=w*(zCoord r s w-s) := by
  unfold zCoord
  field_simp [hw]
  ring

theorem phiQ_conjugate {u q w : ℂ}
    (hu : u≠0) (h1u : 1-u≠0) (hqp : 1+q≠0)
    (hRel : u^2*(1+q)^2=q*(1-u)^3)
    (hw : 1-w≠0) (hqw : 1-q*w≠0)
    (hE : 1-u-(u*(1-u))*zCoord (rQ u q) (sQ u q) w≠0) :
    phiQ u (zCoord (rQ u q) (sQ u q) w)=zCoord (rQ u q) (sQ u q) (q*w) := by
  let r := rQ u q
  let s := sQ u q
  let z := zCoord r s w
  have ⟨hr,hs⟩ := fixed_pair hu h1u hqp hRel
  have er := phiQ_minus_root (r:=r) hE hr
  have es := phiQ_minus_root (r:=s) hE hs
  have hqrs : r-1=q*(s-1) := (rQ_sQ_vQ_relations hu hqp).2.1
  have hzrs : z-r=w*(z-s) := coord_cross hw
  rw [hqrs,hzrs] at er
  have hcross : phiQ u z-r=q*w*(phiQ u z-s) := by
    rw [er,es]
    ring
  have hcross' : (1-q*w)*phiQ u z=(r-s*(q*w)) := by linear_combination hcross
  change phiQ u z=(r-s*(q*w))/(1-q*w)
  apply (eq_div_iff hqw).mpr
  rw [mul_comm]
  exact hcross'

theorem kernelPoly_factor {u z : ℂ} (hu : u≠0) (h1u : 1-u≠0) :
    1-z+u*(1-u)*z^2=(u*(1-u))*(z-cQ u)*(z-vQ u) := by
  unfold cQ vQ
  field_simp [hu,h1u]
  ring

theorem etaQ_factor {u q : ℂ} (hu : u≠0) (hq : q≠0) (h1u : 1-u≠0) (hqp : 1+q≠0) :
    etaQ u q*u*(rQ u q-1)=1 := by
  unfold etaQ rQ
  field_simp [hu,hq,h1u,hqp]
  ring

noncomputable def twistQ (u q : ℂ) (Q : ℂ→ℂ) (w : ℂ) : ℂ :=
  let z:=zCoord (rQ u q) (sQ u q) w
  (z-cQ u)*(z-rQ u q)/(z-1)*Q z

theorem pointwise_twisted_kernel {u q w β : ℂ} (Q : ℂ→ℂ)
    (hu : u≠0) (h1u : 1-u≠0) (hq : q≠0) (hqp : 1+q≠0)
    (hRel : u^2*(1+q)^2=q*(1-u)^3)
    (hw : 1-w≠0) (hqw : 1-q*w≠0) (hwq : q-w≠0)
    (hz1 : zCoord (rQ u q) (sQ u q) w≠1)
    (hzC : zCoord (rQ u q) (sQ u q) w≠cQ u)
    (hzV : zCoord (rQ u q) (sQ u q) w≠vQ u)
    (hE : 1-u-(u*(1-u))*zCoord (rQ u q) (sQ u q) w≠0)
    (hK : let z:=zCoord (rQ u q) (sQ u q) w
          let t:=u*(1-u)
          (1-z+t*z^2)*Q z=t*z+t*z^2*β+t*z*(1-z)*Q (phiQ u z)) :
    twistQ u q Q w-etaQ u q*twistQ u q Q (q*w) =
      seedForcing q (aOneQ u q β) (aInfQ u q β) (aVQ u q β) w := by
  let r := rQ u q
  let z := zCoord r (sQ u q) w
  let t := u*(1-u)
  let A := z*(1+β*z)*(z-r)/((z-1)*(z-vQ u))
  let B := z*(z-r)/(z-vQ u)*Q (phiQ u z)
  have hpoly := kernelPoly_factor (z:=z) hu h1u
  have hK' : t*(z-cQ u)*(z-vQ u)*Q z =
      t*z+t*z^2*β+t*z*(1-z)*Q (phiQ u z) := by
    rw [← hpoly]
    exact hK
  have ht0 : t≠0 := mul_ne_zero hu h1u
  have hA : twistQ u q Q w = A-B := by
    have hqz : Q z=(t*z+t*z^2*β+t*z*(1-z)*Q (phiQ u z))/(t*(z-cQ u)*(z-vQ u)) :=
      (eq_div_iff (mul_ne_zero (mul_ne_zero ht0 (sub_ne_zero.mpr hzC)) (sub_ne_zero.mpr hzV))).mpr
        (by linear_combination hK')
    change (z-cQ u)*(z-r)/(z-1)*Q z=A-B
    rw [hqz]
    unfold A B
    have hz₁ : z-1≠0 := sub_ne_zero.mpr hz1
    have hz₂ : z-cQ u≠0 := sub_ne_zero.mpr hzC
    have hz₃ : z-vQ u≠0 := sub_ne_zero.mpr hzV
    field_simp [ht0,hz₁,hz₂,hz₃]
    ring
  have hB : etaQ u q*twistQ u q Q (q*w)=-B := by
    have hP := phiQ_conjugate hu h1u hqp hRel hw hqw hE
    have h1 := phiQ_minus_one hE
    have hc := phiQ_minus_C h1u hE
    have hr := phiQ_minus_root hE (fixed_pair hu h1u hqp hRel).1
    have hEta := etaQ_factor hu hq h1u hqp
    have hEz : 1-u-t*z=-t*(z-vQ u) := by
      unfold vQ t
      field_simp [hu]
      ring
    change etaQ u q*(((zCoord r (sQ u q) (q*w))-cQ u)*
      ((zCoord r (sQ u q) (q*w))-r)/((zCoord r (sQ u q) (q*w))-1)*
      Q (zCoord r (sQ u q) (q*w))) = -B
    rw [← hP,h1,hc,hr]
    calc
      _ = -(etaQ u q*u*(r-1))*B := by
        dsimp [B]
        rw [hEz]
        field_simp [hu,h1u,ht0,sub_ne_zero.mpr hzV]
        ring
      _ = -B := by rw [hEta]; ring
  rw [hA,hB]
  have he := q_forcing_partialFractions (β:=β) hu h1u hq hqp hw hwq hqw
  change A=_ at he
  rw [← he]
  ring

end A165542Scalar

namespace A165542Scalar
open Filter Set A165542Analytic
open scoped Topology BigOperators

theorem seed_w0_value_imp_model {u q β : ℂ}
    (hu : u≠0) (h1u : 1-u≠0) (hq : q≠0) (h1q : 1-q≠0) (hpq : 1+q≠0)
    (hw : 1+u*q≠0) (hrel : u^2*(1+q)^2=q*(1-u)^3)
    (hseed : seedCandidate q (etaQ u q) (aOneQ u q β) (aInfQ u q β) (aVQ u q β)
      (w0Q u q)=0) :
    (1+β)*(seedLambert q (etaQ u q) (w0Q u q)-(1+u)*UQ u q)=-(1-u)*UQ u q := by
  obtain ⟨hB,hcoeff⟩ := seed_coefficients_Q (β:=β) hu h1u hq h1q hpq hrel
  obtain ⟨hU,hAo⟩ := seed_w0_rationals (β:=β) hu h1u h1q hpq hw
  have hSecond : (aVQ u q β/etaQ u q)*w0Q u q/(1-w0Q u q) = dQ q*(1+β/u)*UQ u q := by
    rw [mul_div_assoc,hU,hB]
  unfold seedCandidate at hseed
  rw [hAo,hSecond,hcoeff] at hseed
  have hz : (dQ q/u)*((1+β)*(seedLambert q (etaQ u q) (w0Q u q)-(1+u)*UQ u q)+
      (1-u)*UQ u q)=0 := by
    field_simp [hu] at hseed ⊢
    linear_combination hseed
  have hdq : dQ q≠0 := div_ne_zero h1q hpq
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (div_ne_zero hdq hu))


theorem eta_power_eq {u q : ℂ} (hu : 1-u≠0) (hq : q≠0) (n : ℕ) :
    etaQ u q*q^(n+1)=(1+q)/(1-u)*q^n := by
  unfold etaQ
  rw [pow_succ]
  field_simp [hu,hq]

theorem w0_coordinates {u q : ℂ} (hu : u≠0) (h1q : 1+q≠0) (h0 : 1+u*q≠0) :
    rQ u q=sQ u q*w0Q u q := by
  unfold rQ sQ w0Q
  field_simp [hu,h1q,h0]

theorem r_continuous_formula {u q : ℂ} (hu : u≠0) (h1u : 1-u≠0)
    (h1q : 1+q≠0) (h0 : 1+u*q≠0)
    (hRel : u^2*(1+q)^2=q*(1-u)^3) :
    rQ u q=(1+q)/((1-u)*(1+u*q)) := by
  have hprod := root_product hu h1u h1q hRel
  have hS : u*(1-u)*sQ u q=(1-u)*(1+u*q)/(1+q) := by
    unfold sQ
    field_simp [hu,h1q]
  have h' : ((1-u)*(1+u*q)/(1+q))*rQ u q=1 := by
    rw [← hS]
    linear_combination hprod
  apply (eq_div_iff (mul_ne_zero h1u h0)).mpr
  field_simp [h1q] at h'
  linear_combination h'

end A165542Scalar


namespace A165542Connection
open A165542Analytic A165542Scalar Filter Set
open scoped Topology BigOperators

noncomputable def rRealQ (u : ℝ) : ℝ := (u+qReal u)/(u*(1+qReal u))
noncomputable def sRealQ (u : ℝ) : ℝ := (1+u*qReal u)/(u*(1+qReal u))

theorem analytic_zCoord {r s w : ℂ} (h : 1-w≠0) : AnalyticAt ℂ (zCoord r s) w :=
  ((analyticAt_const (v:=r)).sub ((analyticAt_const (v:=s)).mul analyticAt_id)).div
    ((analyticAt_const (v:=(1:ℂ))).sub analyticAt_id) h

theorem analytic_phiQ {u z : ℂ} (h : 1-u-(u*(1-u))*z≠0) : AnalyticAt ℂ (phiQ u) z :=
  ((analyticAt_const (v:=(1:ℂ))).sub ((analyticAt_const (v:=u*(1-u))).mul analyticAt_id)).div
    ((analyticAt_const (v:=1-u)).sub ((analyticAt_const (v:=u*(1-u))).mul analyticAt_id)) h

theorem eta_nonresonant_real {c u : ℝ} (hc : c∈Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Ioo 0 c) (hsmall : gReal u*qReal u<1) (n : ℕ) :
    etaQ (u:ℂ) (qReal u:ℂ)*(qReal u:ℂ)^n≠1 := by
  obtain ⟨hh,_,_,hq0,hq1,hg1,_,_⟩ := real_interior_parameters hc hc1 hu
  have hdp : 0<1-u := by linarith [hu.2,hc.2]
  have h1u : (1:ℂ)-(u:ℂ)≠0 := by exact_mod_cast hdp.ne'
  have hq : (qReal u:ℂ)≠0 := by exact_mod_cast hq0.ne'
  have hgQ (k : ℕ) : etaQ (u:ℂ) (qReal u:ℂ)*(qReal u:ℂ)^(k+1)=
      ((gReal u*qReal u^k:ℝ):ℂ) := by
    rw [eta_power_eq h1u hq]
    push_cast [gReal]
    rfl
  cases n with
  | zero =>
    simp only [pow_zero,mul_one]
    intro h
    have he := hgQ 0
    rw [h,pow_one,pow_zero,mul_one,one_mul] at he
    have hgq : gReal u=qReal u := by exact_mod_cast he.symm
    linarith
  | succ k =>
    rw [hgQ k]
    intro he
    have heR : gReal u*qReal u^k=1 := by exact_mod_cast he
    by_cases hk : k=0
    · simp [hk] at heR
      linarith
    · have hpow : (qReal u)^k≤qReal u := by
        simpa only [pow_one] using
          (pow_le_pow_of_le_one hq0.le hq1.le (Nat.pos_of_ne_zero hk))
      have hprod := mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hg1.le)
      linarith

set_option maxHeartbeats 2500000 in
theorem count_model_on_small_positive_parameter
    {c u : ℝ} (hc : c∈Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1) (hu : u∈Ioo 0 c)
    (hsmall : gReal u*qReal u<1) (ht : ‖(tReal u:ℂ)‖<1/6) (hrsmall : rRealQ u<2) :
    A165542.F (tReal u:ℂ)=lambertModelT (tReal u:ℂ) := by
  obtain ⟨hh,_,_,hq0,hq1,hg1,hw0,hw1⟩ := real_interior_parameters hc hc1 hu
  let a : ℂ := u
  let q : ℂ := qReal u
  let r := rQ a q
  let s := sQ a q
  let w₀ := w0Q a q
  let t : ℂ := tReal u
  let C := cQ a
  let V := vQ a
  let Z := zCoord r s
  let Q := A165542.Q t
  let β := A165542.F t-2
  let W := twistQ a q Q
  have ha0 : a≠0 := by dsimp [a]; exact_mod_cast hu.1.ne'
  have hdc : 0<1-u := by linarith [hu.2,hc.2]
  have ha1 : 1-a≠0 := by dsimp [a]; exact_mod_cast hdc.ne'
  have hq0c : q≠0 := by dsimp [q]; exact_mod_cast hq0.ne'
  have hq1c : 1-q≠0 := by dsimp [q]; exact_mod_cast (sub_pos.mpr hq1).ne'
  have hd1 : 0<1+qReal u := by linarith
  have hqp : 1+q≠0 := by dsimp [q]; exact_mod_cast hd1.ne'
  have hprod : 0<1+u*qReal u := by linarith [mul_pos hu.1 hq0]
  have hwp : 1+a*q≠0 := by dsimp [a,q]; exact_mod_cast hprod.ne'
  have hrel : a^2*(1+q)^2=q*(1-a)^3 := q_relation_cast hc hc1 hu
  have htn : t=a*(1-a) := by dsimp [t,tReal,a]; push_cast; rfl
  have ht0 : t≠0 := by rw [htn]; exact mul_ne_zero ha0 ha1
  have hη : etaQ a q≠0 := div_ne_zero hqp (mul_ne_zero ha1 hq0c)
  have hnormq : ‖q‖<1 := by simpa [q,Real.norm_eq_abs,abs_of_pos hq0] using hq1
  have hnormC : ‖C‖≤2 := by
    have hcast : C=((1/(1-u):ℝ):ℂ) := by simp [C,cQ,a]
    rw [hcast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos zero_lt_one hdc)]
    exact (div_le_iff₀ hdc).mpr (by linarith [hu.2,hc.2])
  have hC0 : C≠0 := div_ne_zero one_ne_zero ha1
  have htC : t*C=a := by rw [htn]; unfold C cQ; field_simp [ha1]
  have hCc : 1-C+t*C^2=0 := by rw [htn]; unfold C cQ; field_simp [ha1]; ring
  have hrR : r=(rRealQ u:ℂ) := by simp [r,rQ,rRealQ,a,q]
  have hsR : s=(sRealQ u:ℂ) := by simp [s,sQ,sRealQ,a,q]
  have hwR : w₀=(wReal u:ℂ) := by simp [w₀,w0Q,wReal,a,q]
  have hrr : 0<rRealQ u := div_pos (add_pos hu.1 hq0) (mul_pos hu.1 hd1)
  have hrs : rRealQ u<sRealQ u := by
    unfold rRealQ sRealQ
    apply div_lt_div_of_pos_right _ (mul_pos hu.1 hd1)
    nlinarith [mul_pos hdc (sub_pos.mpr hq1)]
  have hzseg : rRealQ u=sRealQ u*wReal u := by
    have he : r=s*w₀ := w0_coordinates ha0 hqp hwp
    rw [hrR,hsR,hwR] at he
    exact_mod_cast he
  have hqw0R : qReal u<wReal u := by
    unfold wReal
    apply (lt_div_iff₀ hprod).mpr
    have hq' : (qReal u)^2<1 := by nlinarith [mul_pos (sub_pos.mpr hq1) hd1]
    nlinarith [mul_pos hu.1 (sub_pos.mpr hq')]
  have hwq : w₀≠q := by rw [hwR]; dsimp [q]; exact_mod_cast hqw0R.ne'
  have hRnorm : ‖r‖<2 := by simpa [hrR,Real.norm_eq_abs,abs_of_pos hrr] using hrsmall
  have hQ0 : Q 0=0 := A165542.Q_zero t
  have hQh := A165542.analytic_Q_marker ht
  have hZ0 : Z 0=r := by simp [Z,zCoord]
  have hZw0 : Z w₀=0 := by
    change (r-s*w₀)/(1-w₀)=0
    have he : r=s*w₀ := w0_coordinates ha0 hqp hwp
    rw [he,sub_self,zero_div]
  let S : Set ℂ := Complex.ofReal '' Icc (0:ℝ) (wReal u)
  have hS : IsPreconnected S := isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have h0 : (0:ℂ)∈S := ⟨0,⟨le_rfl,hw0.le⟩,Complex.ofReal_zero⟩
  have hwS : w₀∈S := ⟨wReal u,⟨hw0.le,le_rfl⟩,hwR.symm⟩
  have hSd (w : ℂ) (hw : w∈S) : ‖w‖<1 := by
    obtain ⟨v,hv,rfl⟩ := hw
    simpa [Real.norm_eq_abs,abs_of_nonneg hv.1] using hv.2.trans_lt hw1
  have hnZ (w : ℂ) (hw : w∈S) : ‖Z w‖<2 := by
    obtain ⟨v,hv,rfl⟩ := hw
    have h1 : 0<1-v := by linarith [hv.2,hw1]
    have hzCast : Z (v:ℂ)=((rRealQ u-sRealQ u*v)/(1-v):ℝ) := by
      change (r-s*v)/(1-(v:ℂ))=_
      rw [hrR,hsR]
      push_cast
      rfl
    have hnon : 0≤(rRealQ u-sRealQ u*v)/(1-v) := by
      apply div_nonneg _ h1.le
      rw [hzseg,sub_nonneg]
      exact mul_le_mul_of_nonneg_left hv.2 (hrr.le.trans hrs.le)
    have hle : (rRealQ u-sRealQ u*v)/(1-v)≤rRealQ u := by
      apply (div_le_iff₀ h1).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hrs.le) hv.1]
    rw [hzCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnon]
    exact hle.trans_lt hrsmall
  have haZ (w : ℂ) (hw : w∈S) : AnalyticAt ℂ Z w := by
    apply analytic_zCoord
    intro he
    have hw1' := (sub_eq_zero.mp he).symm
    simpa [hw1'] using hSd w hw
  have hQcomp (w : ℂ) (hw : w∈S) : AnalyticAt ℂ (fun z ↦ Q (Z z)) w :=
    AnalyticAt.comp (g:=Q) (f:=Z) (hQh _ (hnZ _ hw)) (haZ w hw)
  have hWmer : MeromorphicOn W S := by
    intro w hw
    have hZ := haZ w hw
    have hn := (hZ.sub (analyticAt_const (v:=C))).mul (hZ.sub (analyticAt_const (v:=r)))
    exact (hn.meromorphicAt.fun_div (hZ.sub (analyticAt_const (v:=(1:ℂ)))).meromorphicAt).fun_mul
      (hQcomp w hw).meromorphicAt
  have haW (w : ℂ) (hw : w∈S) (hn : Z w≠1) : AnalyticAt ℂ W w := by
    have hZ := haZ w hw
    exact ((((hZ.sub (analyticAt_const (v:=C))).mul (hZ.sub (analyticAt_const (v:=r)))).div
      (hZ.sub (analyticAt_const (v:=(1:ℂ)))) (sub_ne_zero.mpr hn)).mul (hQcomp w hw))
  have hR1 : r≠1 := by
    have he := (rQ_sQ_vQ_relations ha0 hqp).2.2.2.2.1
    intro hr
    change (r-1)*((1+q)*a)=q*(1-a) at he
    rw [hr,sub_self,zero_mul] at he
    exact mul_ne_zero hq0c ha1 he.symm
  have hrV : r≠V := by
    have he := (rQ_sQ_vQ_relations ha0 hqp).2.2.2.1
    intro hr
    change (r-V)*((1+q)*a)=a-1 at he
    rw [hr,sub_self,zero_mul] at he
    exact ha1 (sub_eq_zero.mpr (sub_eq_zero.mp he.symm).symm)
  have hrC : r≠C := by
    intro he
    have hr := (fixed_pair ha0 ha1 hqp hrel).1
    change a*(1-a)*r^2-(1-a+a*(1-a))*r+1=0 at hr
    rw [he] at hr
    have hCval : a*(1-a)*C^2-(1-a+a*(1-a))*C+1 = a^2/(1-a) := by
      unfold C cQ
      field_simp [ha1]
      ring
    exact div_ne_zero (pow_ne_zero 2 ha0) ha1 (hCval.symm.trans hr)
  have hEr : 1-a-(a*(1-a))*r≠0 := by
    have he : 1-a-(a*(1-a))*r=-(a*(1-a))*(r-V) := by
      unfold V vQ
      field_simp [ha0]
      ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha0 ha1)) (sub_ne_zero.mpr hrV)
  have htφ : phiQ a r=r := by
    have hr := (fixed_pair ha0 ha1 hqp hrel).1
    change a*(1-a)*r^2-(1-a+a*(1-a))*r+1=0 at hr
    have he := phiQ_minus_root hEr hr
    rw [sub_self,mul_zero,zero_div] at he
    exact sub_eq_zero.mp he
  have hZa := haZ 0 h0
  have hPha : AnalyticAt ℂ (fun w ↦ phiQ a (Z w)) 0 :=
    AnalyticAt.comp (g:=phiQ a) (f:=Z) (by rw [hZ0]; exact analytic_phiQ hEr) hZa
  have hW0 : AnalyticAt ℂ W 0 := haW 0 h0 (hZ0.trans_ne hR1)
  have hWw₀ : AnalyticAt ℂ W w₀ := haW w₀ hwS (hZw0.trans_ne zero_ne_one)
  have hEq : (fun z ↦ W z-etaQ a q*W (q*z)) =ᶠ[𝓝 0]
      seedForcing q (aOneQ a q β) (aInfQ a q β) (aVQ a q β) := by
    have hnb : ∀ᶠ w in 𝓝 (0:ℂ), ‖Z w‖<2 := hZa.continuousAt.norm.tendsto.eventually
      (eventually_lt_nhds (by rw [hZ0]; exact hRnorm))
    have hpb : ∀ᶠ w in 𝓝 (0:ℂ), ‖phiQ a (Z w)‖<2 := hPha.continuousAt.norm.tendsto.eventually
      (eventually_lt_nhds (by rw [hZ0,htφ]; exact hRnorm))
    have hW1a : AnalyticAt ℂ (fun w : ℂ ↦ 1-w) 0 :=
      (analyticAt_const (v:=(1:ℂ))).sub analyticAt_id
    have hW1 : ∀ᶠ w in 𝓝 (0:ℂ), 1-w≠0 := hW1a.continuousAt.tendsto.eventually
      (eventually_ne_nhds (by simp))
    have hWqa : AnalyticAt ℂ (fun w : ℂ ↦ q-w) 0 :=
      (analyticAt_const (v:=q)).sub analyticAt_id
    have hWq : ∀ᶠ w in 𝓝 (0:ℂ), q-w≠0 := hWqa.continuousAt.tendsto.eventually
      (eventually_ne_nhds (by simpa using hq0c))
    have hqWa : AnalyticAt ℂ (fun w : ℂ ↦ 1-q*w) 0 :=
      (analyticAt_const (v:=(1:ℂ))).sub ((analyticAt_const (v:=q)).mul analyticAt_id)
    have hqW : ∀ᶠ w in 𝓝 (0:ℂ), 1-q*w≠0 := hqWa.continuousAt.tendsto.eventually
      (eventually_ne_nhds (by simp))
    have hz1 : ∀ᶠ w in 𝓝 (0:ℂ), Z w≠1 := hZa.continuousAt.tendsto.eventually
      (eventually_ne_nhds (by rw [hZ0]; exact hR1))
    have hzC : ∀ᶠ w in 𝓝 (0:ℂ), Z w≠C := hZa.continuousAt.tendsto.eventually
      (eventually_ne_nhds (by rw [hZ0]; exact hrC))
    have hzV : ∀ᶠ w in 𝓝 (0:ℂ), Z w≠V := hZa.continuousAt.tendsto.eventually
      (eventually_ne_nhds (by rw [hZ0]; exact hrV))
    have hEz : ∀ᶠ w in 𝓝 (0:ℂ), 1-a-(a*(1-a))*Z w≠0 :=
      ((analyticAt_const (v:=1-a)).sub ((analyticAt_const (v:=a*(1-a))).mul hZa)).continuousAt.tendsto.eventually
        (eventually_ne_nhds (by
          change 1-a-(a*(1-a))*Z 0≠0
          rwa [hZ0]))
    filter_upwards [hnb,hpb,hW1,hWq,hqW,hz1,hzC,hzV,hEz] with w hzw hpw h1 hwq hqw hZ1 hZC hZV hE
    have he : ‖A165542.phi t a (Z w)‖≤2 := by rw [htn]; exact hpw.le
    have hE' : 1-a-t*Z w≠0 := by rwa [htn]
    have hQk := A165542.Q_kernel_identity ht hnormC hzw.le he ht0 ha0 hC0 hCc htC hE'
    have hK : let z:=Z w
        (1-z+(a*(1-a))*z^2)*Q z=(a*(1-a))*z+(a*(1-a))*z^2*β+
          (a*(1-a))*z*(1-z)*Q (phiQ a z) := by
      unfold phiQ
      rw [← htn]
      exact hQk
    exact pointwise_twisted_kernel Q ha0 ha1 hq0c hqp hrel h1 hqw hwq hZ1 hZC hZV hE hK
  have hseed := seed_value_from_meromorphic_continuation hS h0 hwS hSd hWmer hW0 hWw₀
    hq0c hη hnormq hwq (eta_nonresonant_real hc hc1 hu hsmall) hEq
  have hWzero : W w₀=0 := by
    change (Z w₀-C)*(Z w₀-r)/(Z w₀-1)*Q (Z w₀)=0
    rw [hZw0,hQ0,mul_zero]
  have hmodel := seed_w0_value_imp_model ha0 ha1 hq0c hq1c hqp hwp hrel (hseed.symm.trans hWzero)
  have hUm : UQ a q=Ucomplex a := by simpa [UQ,a,q] using (Ucomplex_real hh.le).symm
  have hLm : seedLambert q (etaQ a q) w₀=lambertMasked (fun _ ↦ True) wC qC gC a := by
    unfold seedLambert lambertMasked
    apply tsum_congr
    intro n
    have hg : gC a=(1+q)/(1-a) := by simp [gC,qC_real hh.le,a,q]
    have hqC : qC a=q := qC_real hh.le
    have hwC : wC a=w₀ := (wC_real hh.le).trans hwR.symm
    rw [if_true,lambertTerm,hg,hqC,hwC,eta_power_eq ha1 hq0c]
  have hequ : (A165542.F t-1)*Dcomplex a=Ncomplex a := by
    rw [hUm,hLm] at hmodel
    unfold Dcomplex Ncomplex
    unfold β at hmodel
    linear_combination hmodel
  have hn0 : Ncomplex a≠0 := (Ncomplex_analyticAt_nonzero hc hc1 hu).2
  have hd0 : Dcomplex a≠0 := by
    intro h
    rw [h,mul_zero] at hequ
    exact hn0 hequ.symm
  have hft : A165542.F t=lambertModel a := by
    unfold lambertModel
    have he := (eq_div_iff hd0).mpr hequ
    linear_combination he
  rw [lambertModelT,Function.comp_apply,inverse_u_of_t_real (hu.2.trans hc.2)]
  exact hft

end A165542Connection



namespace A165542Recurrence
open Polynomial Module Filter
open scoped BigOperators Topology

noncomputable def shiftPoly (r N : ℕ) (p : ℕ → Polynomial ℂ) (i : ℕ) : Polynomial ℂ :=
  (descPochhammer ℂ (r+N)).comp (Polynomial.X+Polynomial.C ((r:ℂ)-(i:ℂ))) *
    (p i).comp (Polynomial.X-Polynomial.C (i:ℂ))

theorem shiftPoly_eval (r N : ℕ) (p : ℕ → Polynomial ℂ) {i m : ℕ}
    (hi : i≤r) (hm : r-i ≤ m) :
    (shiftPoly r N p i).eval ((m-(r-i):ℕ):ℂ) =
      (descPochhammer ℂ (r+N)).eval (m:ℂ) * (p i).eval ((m:ℂ)-(r:ℂ)) := by
  unfold shiftPoly
  simp only [eval_mul,eval_comp,eval_add,eval_X,eval_C,eval_sub]
  have he : ((m-(r-i):ℕ):ℂ)+(r:ℂ)-(i:ℂ) = (m:ℂ) := by
    rw [Nat.cast_sub hm,Nat.cast_sub hi]
    ring
  have hE : ((m-(r-i):ℕ):ℂ)+((r:ℂ)-(i:ℂ)) = (m:ℂ) := by linear_combination he
  have hn : ((m-(r-i):ℕ):ℂ)-(i:ℂ)=(m:ℂ)-(r:ℂ) := by linear_combination he
  rw [hE,hn]

theorem comp_X_add_ne_zero (p : Polynomial ℂ) (c : ℂ) (hp : p≠0) :
    p.comp (Polynomial.X+Polynomial.C c)≠0 := by
  intro e
  rcases Polynomial.comp_eq_zero_iff.mp e with h | ⟨_,h⟩
  · exact hp h
  · have h1 := congrArg (fun q : Polynomial ℂ ↦ q.coeff 1) h
    simp at h1

theorem shiftPoly_ne_zero {r N : ℕ} {p : ℕ → Polynomial ℂ} {i : ℕ}
    (hp : p i ≠ 0) : shiftPoly r N p i ≠ 0 := by
  unfold shiftPoly
  exact mul_ne_zero (comp_X_add_ne_zero _ _ (monic_descPochhammer ℂ _).ne_zero)
    (by rw [sub_eq_add_neg,← Polynomial.C_neg]; exact comp_X_add_ne_zero _ _ hp)

noncomputable def diagonal (P : Polynomial ℂ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ P.eval (n:ℂ)*PowerSeries.coeff n f

theorem coeff_shifted_diagonal
    (r N : ℕ) (p : ℕ → Polynomial ℂ) (f : PowerSeries ℂ) {i m : ℕ}
    (hi : i∈Finset.range (r+1)) :
    PowerSeries.coeff m (PowerSeries.X^(r-i)*diagonal (shiftPoly r N p i) f) =
      if r-i ≤ m then (descPochhammer ℂ (r+N)).eval (m:ℂ) * (p i).eval ((m:ℂ)-(r:ℂ)) *
        PowerSeries.coeff (m-(r-i)) f else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hm
  · rw [diagonal,PowerSeries.coeff_mk,shiftPoly_eval r N p (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hm]
  · rfl

theorem recurrence_normalized_diagonal
    (r N : ℕ) (p : ℕ → Polynomial ℂ) (a : ℕ → ℂ)
    (h : ∀ n≥N, ∑ i∈Finset.range (r+1), (p i).eval (n:ℂ)*a (n+i) = 0) :
    (∑ i∈Finset.range (r+1),
      PowerSeries.X^(r-i)*diagonal (shiftPoly r N p i) (PowerSeries.mk a)) = 0 := by
  apply PowerSeries.ext
  intro m
  rw [map_sum, map_zero]
  have hcoef (i : ℕ) (hi : i∈Finset.range (r+1)) := coeff_shifted_diagonal r N p (PowerSeries.mk a) (m:=m) hi
  by_cases hm : m<r+N
  · apply Finset.sum_eq_zero
    intro i hi
    rw [hcoef i hi,descPochhammer_eval_coe_nat_of_lt (R:=ℂ) hm]
    split <;> simp
  · have hrm : r ≤ m := by omega
    have hNm : N ≤ m-r := by omega
    have hsum : (∑ i ∈ Finset.range (r+1),
      PowerSeries.coeff m (PowerSeries.X ^ (r-i) * diagonal (shiftPoly r N p i) (PowerSeries.mk a))) =
        (descPochhammer ℂ (r+N)).eval (m:ℂ) *
        ∑ i∈Finset.range (r+1), (p i).eval ((m-r:ℕ):ℂ)*a (m-r+i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i≤r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hmi : r-i ≤ m := by omega
      rw [hcoef i hi,if_pos hmi,PowerSeries.coeff_mk,Nat.cast_sub hrm]
      have he : m-(r-i)=m-r+i := by omega
      rw [he,mul_assoc]
    rw [hsum,h (m-r) hNm,mul_zero]

noncomputable def fallSequence : Polynomial.Sequence ℂ where
  elems' := descPochhammer ℂ
  degree_eq' := by
    intro i
    rw [Polynomial.degree_eq_natDegree (monic_descPochhammer ℂ i).ne_zero,descPochhammer_natDegree]

noncomputable def fallBasis : Basis ℕ ℂ (Polynomial ℂ) :=
  fallSequence.basis (fun i ↦ by
    change IsUnit (descPochhammer ℂ i).leadingCoeff
    rw [(monic_descPochhammer ℂ i).leadingCoeff]
    exact isUnit_one)

noncomputable def fallRepr (p : Polynomial ℂ) : ℕ →₀ ℂ := fallBasis.repr p

theorem fallRepr_sum (p : Polynomial ℂ) (s : Finset ℕ)
    (hs : (fallRepr p).support ⊆ s) :
    (∑ i ∈ s, Polynomial.C (fallRepr p i) * descPochhammer ℂ i) = p := by
  have h := fallBasis.linearCombination_repr p
  rw [Finsupp.linearCombination_apply] at h
  change (fallRepr p).sum (fun i a ↦ a • fallBasis i) = p at h
  rw [Finsupp.sum_of_support_subset _ hs] at h
  · simpa [fallBasis,fallSequence,Polynomial.smul_eq_C_mul] using h
  · intro i _
    exact zero_smul _ _

theorem diagonal_fall (f : PowerSeries ℂ) (j : ℕ) :
    diagonal (descPochhammer ℂ j) f =
      PowerSeries.X^j * ((PowerSeries.derivative ℂ)^[j]) f := by
  apply PowerSeries.ext
  intro m
  rw [PowerSeries.coeff_X_pow_mul',diagonal,PowerSeries.coeff_mk]
  by_cases hm : j ≤ m
  · rw [if_pos hm,PowerSeries.coeff_iterate_derivative]
    have he : m-j+j=m := Nat.sub_add_cancel hm
    rw [← Nat.add_descFactorial_eq_ascFactorial,he,descPochhammer_eval_eq_descFactorial]
  · rw [if_neg hm,descPochhammer_eval_coe_nat_of_lt (R:=ℂ) (Nat.lt_of_not_ge hm),zero_mul]


theorem diagonal_expansion (p : Polynomial ℂ) (s : Finset ℕ) (f : PowerSeries ℂ)
    (hs : (fallRepr p).support ⊆ s) :
    diagonal p f = ∑ j ∈ s, PowerSeries.C (fallRepr p j) *
      (PowerSeries.X^j * ((PowerSeries.derivative ℂ)^[j]) f) := by
  apply PowerSeries.ext
  intro n
  have he := congrArg (Polynomial.evalRingHom (n:ℂ)) (fallRepr_sum p s hs)
  simp only [map_sum,map_mul] at he
  change (∑ j∈s, (Polynomial.C (fallRepr p j)).eval (n:ℂ) *
    (descPochhammer ℂ j).eval (n:ℂ)) = p.eval (n:ℂ) at he
  simp only [Polynomial.eval_C] at he
  rw [diagonal,PowerSeries.coeff_mk,← he,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← diagonal_fall,PowerSeries.coeff_C_mul,diagonal,PowerSeries.coeff_mk,mul_assoc]

noncomputable def odePoly (r N : ℕ) (p : ℕ → Polynomial ℂ) (j : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (r+1), Polynomial.C (fallRepr (shiftPoly r N p i) j) *
    Polynomial.X^(r-i+j)

theorem odePoly_ne_zero
    {r N i j : ℕ} {p : ℕ → Polynomial ℂ}
    (hi : i∈Finset.range (r+1))
    (hb : fallRepr (shiftPoly r N p i) j ≠ 0) :
    odePoly r N p j ≠ 0 := by
  intro hz
  have he := congrArg (fun q : Polynomial ℂ ↦ q.coeff (r-i+j)) hz
  unfold odePoly at he
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero] at he
  rw [Finset.sum_eq_single i] at he
  · simp at he
    exact hb he
  · intro k hk hki
    have hi' := Finset.mem_range.mp hi
    have hk' := Finset.mem_range.mp hk
    rw [if_neg (by omega : r-i+j≠r-k+j),mul_zero]
  · intro h
    exact (h hi).elim

theorem recurrence_to_formal_ODE
    (r N : ℕ) (p : ℕ → Polynomial ℂ) (a : ℕ → ℂ)
    (hnz : ∃ i∈Finset.range (r+1), p i≠0)
    (h : ∀ n≥N, ∑ i∈Finset.range (r+1), (p i).eval (n:ℂ)*a (n+i) = 0) :
    ∃ (d : ℕ) (P : ℕ → Polynomial ℂ), P d≠0 ∧
      (∑ j∈Finset.range (d+1), (P j : PowerSeries ℂ) *
        ((PowerSeries.derivative ℂ)^[j]) (PowerSeries.mk a))=0 := by
  classical
  let s := Finset.range (r+1)
  let b : ℕ → (ℕ →₀ ℂ) := fun i ↦ fallRepr (shiftPoly r N p i)
  let S := s.biUnion (fun i ↦ (b i).support)
  obtain ⟨i,hi,hPi⟩ := hnz
  have hbi : b i≠0 := by
    intro hb
    have hn : shiftPoly r N p i = 0 := by
      apply fallBasis.repr.injective
      simpa [b,fallRepr] using hb
    exact shiftPoly_ne_zero hPi hn
  have hS : S.Nonempty := by
    obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr hbi
    exact ⟨j,Finset.mem_biUnion.mpr ⟨i,hi,hj⟩⟩
  let d := S.max' hS
  have hd : d∈S := Finset.max'_mem .. 
  obtain ⟨i₀,hi₀,hdi₀⟩ := Finset.mem_biUnion.mp hd
  refine ⟨d,odePoly r N p,odePoly_ne_zero hi₀ (Finsupp.mem_support_iff.mp hdi₀),?_⟩
  have hsub (i : ℕ) (hi : i∈s) : (b i).support⊆Finset.range (d+1) := by
    intro j hj
    have hmem : j∈S := Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hmem))
  have hn := recurrence_normalized_diagonal r N p a h
  let f : PowerSeries ℂ := PowerSeries.mk a
  change ∑ i ∈ s, PowerSeries.X^(r-i)*diagonal (shiftPoly r N p i) f=0 at hn
  have hex : (∑ i∈s, PowerSeries.X^(r-i)*diagonal (shiftPoly r N p i) f) =
      ∑ i∈s, ∑ j∈Finset.range (d+1), (PowerSeries.C (b i j)*PowerSeries.X^(r-i+j)) *
        ((PowerSeries.derivative ℂ)^[j]) f := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [diagonal_expansion _ _ _ (hsub i hi),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add]
    ac_rfl
  rw [hex,Finset.sum_comm] at hn
  have hcoe (j : ℕ) : ((odePoly r N p j : Polynomial ℂ) : PowerSeries ℂ) =
      ∑ i∈s, PowerSeries.C (b i j)*PowerSeries.X^(r-i+j) := by
    unfold odePoly
    change Polynomial.coeToPowerSeries.ringHom
      (∑ i∈s, Polynomial.C (b i j)*Polynomial.X^(r-i+j))=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X,Polynomial.coe_C]
  change (∑ j∈Finset.range (d+1), (odePoly r N p j : PowerSeries ℂ) *
    ((PowerSeries.derivative ℂ)^[j]) f)=0
  convert hn using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hcoe,Finset.sum_mul]



noncomputable def taylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (n.factorial:ℂ)

theorem factorial_cast_ne_zero (n : ℕ) : (n.factorial:ℂ)≠0 := by
  exact_mod_cast Nat.factorial_ne_zero n

theorem taylor_deriv (f : ℂ → ℂ) : taylor (deriv f) = PowerSeries.derivative ℂ (taylor f) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative]
  simp only [taylor,PowerSeries.coeff_mk]
  rw [← iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
  field_simp [factorial_cast_ne_zero,show ((n+1:ℕ):ℂ)≠0 by exact_mod_cast Nat.succ_ne_zero n]
  rw [Nat.cast_add,Nat.cast_one]

theorem taylor_iteratedDeriv (f : ℂ → ℂ) (j : ℕ) :
    taylor (iteratedDeriv j f) = ((PowerSeries.derivative ℂ)^[j]) (taylor f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,taylor_deriv,ih,Function.iterate_succ_apply']

theorem sum_div_scalar {ι : Type*} (s : Finset ι) (f : ι → ℂ) (z : ℂ) :
    (∑ i∈s, f i)/z = ∑ i∈s, f i/z := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem taylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f*g) = taylor f*taylor g := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [taylor,PowerSeries.coeff_mk]
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,sum_div_scalar]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hC := Nat.choose_mul_factorial_mul_factorial hi'
  have hC' : ((n.choose i:ℕ):ℂ)*(i.factorial:ℂ)*((n-i).factorial:ℂ)=n.factorial := by
    exact_mod_cast hC
  rw [div_mul_div_comm]
  refine (div_eq_div_iff (factorial_cast_ne_zero n)
    (mul_ne_zero (factorial_cast_ne_zero i) (factorial_cast_ne_zero (n-i)))).mpr ?_
  linear_combination (iteratedDeriv i f 0*iteratedDeriv (n-i) g 0)*hC'

theorem taylor_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i∈s, AnalyticAt ℂ (f i) 0) :
    taylor (fun z ↦ ∑ i∈s, f i z) = ∑ i∈s, taylor (f i) := by
  apply PowerSeries.ext
  intro n
  rw [map_sum]
  simp only [taylor,PowerSeries.coeff_mk]
  rw [iteratedDeriv_fun_sum (fun i hi ↦ (h i hi).contDiffAt),sum_div_scalar]

theorem taylor_polynomial (p : Polynomial ℂ) : taylor p.eval = (p : PowerSeries ℂ) := by
  classical
  have hv : p.eval = fun z ↦ ∑ i∈p.support, p.coeff i*z^i := by
    funext z
    rw [Polynomial.eval_eq_sum]
    rfl
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe,taylor,PowerSeries.coeff_mk,hv]
  have hf (i : ℕ) (_ : i∈p.support) : ContDiffAt ℂ n (fun z : ℂ ↦ p.coeff i*z^i) 0 := by
    fun_prop
  rw [iteratedDeriv_fun_sum hf,sum_div_scalar]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  by_cases h : n∈p.support
  · rw [Finset.sum_eq_single n]
    · rw [if_pos rfl,mul_div_cancel_right₀ _ (factorial_cast_ne_zero n)]
    · intro k hk hkn
      simp [hkn.symm]
    · intro hn
      exact (hn h).elim
  · rw [Polynomial.notMem_support_iff.mp h]
    apply Finset.sum_eq_zero
    intro i hi
    have hni : n≠i := fun he => h (he.symm ▸ hi)
    simp [hni]

theorem taylor_of_powerSeries {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0) :
    taylor f = PowerSeries.mk a := by
  have hS := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  have hE := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hS
  simp only [taylor,hE]

theorem taylor_zero_germ {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (hT : taylor f=0) :
    f =ᶠ[𝓝 0] 0 := by
  have hs := h.hasFPowerSeriesAt
  have hcoeff (n : ℕ) : iteratedDeriv n f 0/(n.factorial:ℂ)=0 := by
    have he := congrArg (PowerSeries.coeff n) hT
    simpa [taylor] using he
  have he : (fun n : ℕ ↦ iteratedDeriv n f 0/(n.factorial:ℂ))=0 := funext hcoeff
  rw [he,FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] at hs
  exact hs.eventually_eq_zero

theorem recurrence_to_analytic_ODE
    {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0)
    (r N : ℕ) (p : ℕ → Polynomial ℂ)
    (hnz : ∃ i∈Finset.range (r+1), p i≠0)
    (h : ∀ n≥N, ∑ i∈Finset.range (r+1), (p i).eval (n:ℂ)*a (n+i) = 0) :
    ∃ (d : ℕ) (P : ℕ → Polynomial ℂ), P d≠0 ∧
      (fun z ↦ ∑ j∈Finset.range (d+1), (P j).eval z*((deriv^[j]) f z)) =ᶠ[𝓝 0] 0 := by
  obtain ⟨d,P,hP,hODE⟩ := recurrence_to_formal_ODE r N p a hnz h
  refine ⟨d,P,hP,?_⟩
  let hF (j : ℕ) : ℂ → ℂ := fun z ↦ (P j).eval z*((deriv^[j]) f z)
  have hPa (j : ℕ) : AnalyticAt ℂ (P j).eval 0 := by
    have hp := (analyticAt_id : AnalyticAt ℂ (fun x : ℂ ↦ x) 0).aeval_polynomial (P j)
    simpa [Polynomial.coe_aeval_eq_eval] using hp
  have hd (j : ℕ) : AnalyticAt ℂ ((deriv^[j]) f) 0 := hf.analyticAt.iterated_deriv j
  have hFanalytic (j : ℕ) : AnalyticAt ℂ (hF j) 0 := (hPa j).mul (hd j)
  have hFtaylor (j : ℕ) : taylor (hF j) =
      (P j : PowerSeries ℂ) * ((PowerSeries.derivative ℂ)^[j]) (PowerSeries.mk a) := by
    change taylor ((P j).eval * ((deriv^[j]) f)) = _
    rw [taylor_mul (hPa j) (hd j),taylor_polynomial,← iteratedDeriv_eq_iterate,
      taylor_iteratedDeriv,taylor_of_powerSeries hf]
  let G : ℂ → ℂ := fun z ↦ ∑ j∈Finset.range (d+1), hF j z
  have hGa : AnalyticAt ℂ G 0 := (Finset.range (d+1)).analyticAt_fun_sum (fun j _ => hFanalytic j)
  have hGt : taylor G=0 := by
    rw [taylor_sum _ _ (fun j _ => hFanalytic j)]
    simp_rw [hFtaylor]
    exact hODE
  exact taylor_zero_germ hGa hGt



theorem exponential_bound_yields_power_series {a : ℕ → ℂ} {A B : ℝ}
    (hB : 0≤B) {r : NNReal} (hr : 0<r) (hBr : B*(r:ℝ)<1)
    (h : ∀ n, ‖a n‖≤A*B^n) :
    HasFPowerSeriesAt (fun z : ℂ ↦ ∑' n, a n*z^n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  let Fp := FormalMultilinearSeries.ofScalars ℂ a
  have hs : Summable (fun n : ℕ ↦ A*(B*(r:ℝ))^n) :=
    (summable_geometric_of_lt_one (mul_nonneg hB r.coe_nonneg) hBr).mul_left A
  have hh : Summable (fun n : ℕ ↦ ‖Fp n‖*(r:ℝ)^n) := by
    apply hs.of_nonneg_of_le
    · intro n
      exact mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
    · intro n
      rw [show ‖Fp n‖=‖a n‖ from FormalMultilinearSeries.ofScalars_norm _ _ _,mul_pow,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg r.coe_nonneg _)
  have hrad := Fp.le_radius_of_summable_norm hh
  have hpos : 0<Fp.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hr) hrad
  have hp := (Fp.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt
  have heq : Fp.sum = fun z : ℂ ↦ ∑' n, a n*z^n := by
    change FormalMultilinearSeries.ofScalarsSum a = _
    simpa only [smul_eq_mul] using (FormalMultilinearSeries.ofScalarsSum_eq_tsum (E:=ℂ) a)
  rwa [heq] at hp


end A165542Recurrence

namespace A165542Connection
open A165542Analytic A165542Scalar A165542Recurrence Filter Set
open scoped Topology BigOperators

noncomputable def rAlt (u : ℝ) : ℝ := (1+qReal u)/((1-u)*(1+u*qReal u))
noncomputable def tLine (u : ℝ) : ℂ := tReal u
noncomputable def countOGF (z : ℂ) : ℂ := ∑' n, (A165542.seq n:ℂ)*z^n

theorem tLine_continuous : Continuous tLine :=
  Complex.continuous_ofReal.comp (continuous_id.mul (continuous_const.sub continuous_id))

theorem q_at_zero : ContinuousAt qReal 0 ∧ qReal 0=0 := by
  have hH : ContinuousAt H 0 :=
    (continuousAt_const.mul (continuousAt_id.pow _)).div
      ((continuousAt_const.sub continuousAt_id).pow _) (by norm_num)
  have hD : ContinuousAt dReal 0 :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub hH)
  have hD0 : dReal 0=1 := by norm_num [dReal,H]
  refine ⟨(continuousAt_const.sub hD).div (continuousAt_const.add hD) ?_,?_⟩
  · simp [hD0]
  · simp [qReal,hD0]

theorem small_real_bounds {c : ℝ} (hc : c∈Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), u∈Ioo 0 c ∧ gReal u*qReal u<1 ∧ ‖tLine u‖<1/6 ∧ rRealQ u<2 := by
  obtain ⟨hqC,hq0⟩ := q_at_zero
  have hg : ContinuousAt gReal 0 :=
    (continuousAt_const.add hqC).div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hgq : ∀ᶠ u in 𝓝 (0:ℝ), gReal u*qReal u<1 :=
    (hg.mul hqC).tendsto.eventually (eventually_lt_nhds (by simp [hq0]))
  have hR : ContinuousAt rAlt 0 :=
    (continuousAt_const.add hqC).div
      ((continuousAt_const.sub continuousAt_id).mul
        (continuousAt_const.add (continuousAt_id.mul hqC))) (by simp)
  have hRa : ∀ᶠ u in 𝓝 (0:ℝ), rAlt u<2 := hR.tendsto.eventually
    (eventually_lt_nhds (by norm_num [rAlt,hq0]))
  have ht : ∀ᶠ u in 𝓝 (0:ℝ), ‖tLine u‖<1/6 := tLine_continuous.continuousAt.norm.tendsto.eventually
    (eventually_lt_nhds (by norm_num [tLine,tReal]))
  have hc0 : ∀ᶠ u in 𝓝 (0:ℝ), u<c := eventually_lt_nhds hc.1
  have hgt : ∀ᶠ u in 𝓝[>] (0:ℝ), 0<u := eventually_mem_nhdsWithin
  filter_upwards [hgt, hc0.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0),
    hgq.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0),
    hRa.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0),
    ht.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with u hu huc huq huR hut
  refine ⟨⟨hu,huc⟩,huq,hut,?_⟩
  have heq : rRealQ u=rAlt u := by
    obtain ⟨_,_,_,hq,_,_,_,_⟩ := real_interior_parameters hc hc1 ⟨hu,huc⟩
    have hu0 : (u:ℂ)≠0 := by exact_mod_cast hu.ne'
    have hu1 : (1:ℂ)-(u:ℂ)≠0 := by exact_mod_cast (by linarith [hc.2] : 1-u≠0)
    have hq1 : (1:ℂ)+(qReal u:ℂ)≠0 := by exact_mod_cast (by linarith : 1+qReal u≠0)
    have hpr : (1:ℂ)+(u:ℂ)*(qReal u:ℂ)≠0 :=
      by exact_mod_cast (by linarith [mul_pos hu hq] : 1+u*qReal u≠0)
    have hh := r_continuous_formula hu0 hu1 hq1 hpr (q_relation_cast hc hc1 ⟨hu,huc⟩)
    unfold rQ at hh
    unfold rRealQ rAlt
    exact_mod_cast hh
  rwa [heq]

theorem countOGF_germ : HasFPowerSeriesAt countOGF
    (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (A165542.seq n:ℂ))) 0 := by
  have hb (n : ℕ) : ‖(A165542.seq n:ℂ)‖≤2*(6:ℝ)^n := by
    cases n with
    | zero =>
      have hn : A165542.seq 0=1 := rfl
      rw [hn,Nat.cast_one]
      norm_num
    | succ n =>
      have he : A165542.seq (n+1)≤2*6^(n+1) := by
        have h := A165542.levels_exponential_bound n
        unfold A165542.seq
        rw [Nat.pow_succ]
        omega
      simpa [Complex.norm_natCast] using (show (A165542.seq (n+1):ℝ)≤2*(6:ℝ)^(n+1) by exact_mod_cast he)
  exact exponential_bound_yields_power_series (by norm_num) (r:=(1/12:NNReal))
    (by norm_num) (by norm_num) hb

theorem lambertModelT_meromorphic_at_real
    {c u : ℝ} (hc : c∈Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1) (hu : u∈Ioo 0 c) :
    MeromorphicAt lambertModelT (tLine u) := by
  have hT : tReal u < 1/4 := by
    have h0 : 0 < 1-2*u := by linarith [hu.2,hc.2]
    unfold tReal
    nlinarith [sq_pos_of_pos h0]
  have ha := (inverse_u_germ hT).1
  apply MeromorphicAt.comp_analyticAt _ ha
  rw [inverse_u_of_t_real (hu.2.trans hc.2)]
  exact (analyticAt_const (v:=(1:ℂ))).meromorphicAt.fun_add
    (((Ncomplex_analyticAt_nonzero hc hc1 hu).1.meromorphicAt).fun_div
      (Dcomplex_meromorphicAt hc hc1 hu))

theorem tLine_punctured {c u : ℝ} (hc : c<(1:ℝ)/2) (hu : u∈Ioo 0 c) :
    Tendsto tLine (𝓝[≠] u) (𝓝[≠] (tLine u)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tLine_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  have hI : ∀ᶠ v in 𝓝 u, v∈Ioo 0 c := Ioo_mem_nhds hu.1 hu.2
  filter_upwards [hI.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] u≤𝓝 u),
    (eventually_mem_nhdsWithin : ∀ᶠ v in 𝓝[≠] u, v∈({u} : Set ℝ)ᶜ)] with v hv hvn
  intro he
  have heq : tReal v=tReal u := Complex.ofReal_injective he
  exact hvn (tReal_strictMono.injOn ⟨hv.1.le,(hv.2.trans hc).le⟩
    ⟨hu.1.le,(hu.2.trans hc).le⟩ heq)

theorem model_eventually_eq {c u : ℝ} (hc : c∈Ioo 0 ((1:ℝ)/2)) (hc1 : H c=1)
    (hu : u∈Ioo 0 c) (hA : AnalyticAt ℂ countOGF (tLine u))
    (he : ∀ᶠ v in 𝓝 u, countOGF (tLine v)=lambertModelT (tLine v)) :
    countOGF =ᶠ[𝓝[≠] (tLine u)] lambertModelT := by
  have hD := hA.meromorphicAt.sub (lambertModelT_meromorphic_at_real hc hc1 hu)
  rcases hD.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · filter_upwards [hz] with z hz
    exact sub_eq_zero.mp hz
  · exfalso
    have hne := (tLine_punctured hc.2 hu).eventually hn
    obtain ⟨v,hv,hvn⟩ := ((he.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] u≤𝓝 u)).and hne).exists
    exact hvn (sub_eq_zero.mpr hv)

theorem iterated_punctured_congr {f g : ℂ → ℂ} {b : ℂ}
    (h : f=ᶠ[𝓝[≠] b] g) (j : ℕ) :
    ((deriv^[j]) f)=ᶠ[𝓝[≠] b] ((deriv^[j]) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.nhdsNE_deriv

set_option maxHeartbeats 2600000 in
theorem no_polynomial_recurrence_for_count :
    ¬ ∃ (r N : ℕ) (p : ℕ → Polynomial ℂ),
      (∃ i∈Finset.range (r+1), p i≠0) ∧
      ∀ n≥N, ∑ i∈Finset.range (r+1), (p i).eval (n:ℂ)*(A165542.seq (n+i):ℂ)=0 := by
  rintro ⟨r,N,p,hnz,h⟩
  obtain ⟨d,P,hP,hO⟩ := recurrence_to_analytic_ODE countOGF_germ r N p hnz h
  let OD (f : ℂ→ℂ) (z : ℂ) := ∑ j∈Finset.range (d+1), (P j).eval z*((deriv^[j]) f z)
  have hOf : OD countOGF=ᶠ[𝓝 0] 0 := hO
  obtain ⟨c,hc,hc1,hNo⟩ := lambert_model_T_not_poly_ode
  have hTo : Tendsto tLine (𝓝 (0:ℝ)) (𝓝 0) := by
    have he : tLine 0=0 := by simp [tLine,tReal]
    rw [← he]
    exact tLine_continuous.continuousAt.tendsto
  have hAo : ∀ᶠ u in 𝓝 (0:ℝ), AnalyticAt ℂ countOGF (tLine u) :=
    hTo.eventually countOGF_germ.analyticAt.eventually_analyticAt
  have hOO : ∀ᶠ u in 𝓝 (0:ℝ), OD countOGF=ᶠ[𝓝 (tLine u)] 0 :=
    hTo.eventually hOf.eventuallyEq_nhds
  have hSm := eventually_nhdsWithin_iff.mp (small_real_bounds hc hc1)
  have hEvt := hAo.and (hOO.and hSm)
  obtain ⟨S,hS,hOpen,hs0⟩ := eventually_nhds_iff.mp hEvt
  have hSnear : ∀ᶠ u in 𝓝[>] (0:ℝ), u∈S :=
    nhdsWithin_le_nhds (hOpen.mem_nhds hs0)
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0<u := eventually_mem_nhdsWithin
  obtain ⟨u,huS,hu0⟩ := (hSnear.and hpos).exists
  obtain ⟨hA,hLocal,hSm_u⟩ := hS u huS
  have hU : u∈Ioo 0 c := (hSm_u hu0).1
  have heq : ∀ᶠ v in 𝓝 u, countOGF (tLine v)=lambertModelT (tLine v) := by
    have hL : ∀ᶠ v in 𝓝 u, v∈S := hOpen.mem_nhds huS
    filter_upwards [hL,eventually_gt_nhds hu0] with v hvS hv0
    obtain ⟨hv,hsmall,hT,hr⟩ := (hS v hvS).2.2 hv0
    have hf := (A165542.F_eq_countSeries (t:=tLine v) hT).symm
    exact hf.trans (count_model_on_small_positive_parameter hc hc1 hv hsmall hT hr)
  have hEq := model_eventually_eq hc hc1 hU hA heq
  have hDer : ∀ᶠ z in 𝓝[≠] (tLine u), ∀ j∈Finset.range (d+1),
      ((deriv^[j]) countOGF z)=((deriv^[j]) lambertModelT z) :=
    (eventually_all_finset _).2 (fun j _ ↦ iterated_punctured_congr hEq j)
  have hh : OD lambertModelT=ᶠ[𝓝[≠] (tLine u)] 0 := by
    filter_upwards [hDer,hLocal.filter_mono nhdsWithin_le_nhds] with z hz h₀
    rw [← h₀]
    unfold OD
    apply Finset.sum_congr rfl
    intro j hj
    rw [hz j hj]
  exact hNo (tLine u) ⟨u,hU,rfl⟩ ⟨d,P,hP,hh⟩

end A165542Connection

namespace A165542
open scoped BigOperators

def contains4123 {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∃ (i j k l : Fin n), i<j ∧ j<k ∧ k<l ∧ f j<f k ∧ f k<f l ∧ f l<f i

def contains4231 {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∃ (i j k l : Fin n), i<j ∧ j<k ∧ k<l ∧ f l<f j ∧ f j<f k ∧ f k<f i

theorem idxAvoid_iff_two_patterns {n : ℕ} (f : Fin n → Fin n) :
    idxAvoid f ↔ ¬contains4123 f ∧ ¬contains4231 f := by
  constructor
  · intro h
    constructor
    · rintro ⟨i,j,k,l,hij,hjk,hkl,hfv,hfw,hfx⟩
      exact (h i j k l hij hjk hkl (hfv.trans (hfw.trans hfx)) (hfw.trans hfx) hfx hfv)
        (Or.inl hfw)
    · rintro ⟨i,j,k,l,hij,hjk,hkl,hfv,hfw,hfx⟩
      exact (h i j k l hij hjk hkl (hfw.trans hfx) hfx (hfv.trans (hfw.trans hfx)) hfw)
        (Or.inr hfv)
  · rintro ⟨h₄,h₃⟩ i j k l hij hjk hkl hv hw hx hy (hz | hz)
    · exact h₄ ⟨i,j,k,l,hij,hjk,hkl,hy,hz,hx⟩
    · exact h₃ ⟨i,j,k,l,hij,hjk,hkl,hz,hy,hw⟩

noncomputable def patternEquiv (n : ℕ) :
    {p : Equiv.Perm (Fin n) // ¬contains4123 p ∧ ¬contains4231 p} ≃
      {w : List Nat // w∈levels n} where
  toFun p :=
    ⟨List.ofFn (fun i => (p.1 i).val),
      (mem_levels _ _).mpr ((rank_list_normalization p.1
        (fun i j h => p.1.injective h) p.1.surjective).mp
        ((idxAvoid_iff_two_patterns p.1).mpr p.2))⟩
  invFun w :=
    let h := (mem_levels _ _).mp w.2
    ⟨Equiv.ofBijective (rankFn h)
      ⟨fun i j he => rankFn_injective h i j he,rankFn_surjective h⟩,
      (idxAvoid_iff_two_patterns (rankFn h)).mp (rankFn_avoids h)⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hw := (rank_list_normalization p.1 (fun i j he => p.1.injective he)
      p.1.surjective).mp ((idxAvoid_iff_two_patterns p.1).mpr p.2)
    change rankFn hw i=p.1 i
    have hf := rank_list_injective (rankFn_word hw)
    exact congrFun hf i
  right_inv w := by
    apply Subtype.ext
    exact rankFn_word ((mem_levels _ _).mp w.2)

noncomputable def patternCount (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // ¬contains4123 p ∧ ¬contains4231 p}

theorem patternCount_eq_seq (n : ℕ) : patternCount n=seq n := by
  classical
  unfold patternCount
  rw [Nat.card_congr (patternEquiv n)]
  let s := (levels n).toFinset
  have hm : ∀ w : List Nat, w∈s ↔ w∈levels n := fun w => List.mem_toFinset
  let : Fintype {w : List Nat // w∈levels n} := Fintype.ofFinset s hm
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_ofFinset s hm).trans (List.toFinset_card_of_nodup (nodup_levels n))

end A165542

namespace A165542Connection
open scoped BigOperators

theorem no_polynomial_recurrence_for_perm_avoidance
    {R : Type*} [Semiring R] (φ : R →+* ℂ) (hφ : Function.Injective φ) :
    ¬ ∃ (r N : ℕ) (p : ℕ → Polynomial R),
      (∃ i∈Finset.range (r+1), p i≠0) ∧
      ∀ n≥N, ∑ i∈Finset.range (r+1), (p i).eval (n:R)*(A165542.patternCount (n+i):R)=0 := by
  rintro ⟨r,N,p,hnz,h⟩
  let q : ℕ → Polynomial ℂ := fun i ↦ (p i).map φ
  have hq : ∃ i∈Finset.range (r+1), q i≠0 := by
    obtain ⟨i,hi,hn⟩ := hnz
    exact ⟨i,hi,((Polynomial.map_ne_zero_iff hφ).mpr hn)⟩
  apply no_polynomial_recurrence_for_count
  refine ⟨r,N,q,hq,?_⟩
  intro n hn
  have he := congrArg φ (h n hn)
  simp only [map_sum,map_mul,map_zero] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro i hi
  have hev : (q i).eval (n:ℂ) = φ ((p i).eval (n:R)) := by
    change ((p i).map φ).eval (n:ℂ)=_
    simpa only [map_natCast] using Polynomial.eval_map_apply (p:=p i) φ (n:R)
  rw [hev,map_natCast,A165542.patternCount_eq_seq]

end A165542Connection


namespace A165542Connection
open scoped BigOperators

theorem no_polynomial_recurrence_integer :
    ¬ ∃ (r N : ℕ) (p : ℕ → Polynomial ℤ),
      (∃ i∈Finset.range (r+1), p i≠0) ∧
      ∀ n≥N, ∑ i∈Finset.range (r+1), (p i).eval (n:ℤ)*(A165542.patternCount (n+i):ℤ)=0 :=
  no_polynomial_recurrence_for_perm_avoidance (Int.castRingHom ℂ) Int.cast_injective

theorem no_polynomial_recurrence_rational :
    ¬ ∃ (r N : ℕ) (p : ℕ → Polynomial ℚ),
      (∃ i∈Finset.range (r+1), p i≠0) ∧
      ∀ n≥N, ∑ i∈Finset.range (r+1), (p i).eval (n:ℚ)*(A165542.patternCount (n+i):ℚ)=0 :=
  no_polynomial_recurrence_for_perm_avoidance (Rat.castHom ℂ) Rat.cast_injective

end A165542Connection

/- A165542, exact official representation. The generating-tree approach starts
   from Albert, Homberger, Pantone, Shar and Vatter (arXiv:1510.00269, §5.2);
   the separate obstruction below is by a Lambert quotient's infinitely many poles. -/

namespace A165542OfficialBridge

open OMA.S_oeis_a165542
open scoped BigOperators

theorem pat4123 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Contains σ p4123 ↔ A165542.contains4123 σ := by
  constructor
  · rintro ⟨f,hf,hp⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · exact (hp 1 2).2 (by decide)
    · exact (hp 2 3).2 (by decide)
    · exact (hp 3 0).2 (by decide)
  · rintro ⟨i,j,k,l,hij,hjk,hkl,hjk',hkl',hli'⟩
    refine ⟨![i,j,k,l], ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all <;> omega
    · intro x y
      fin_cases x <;> fin_cases y <;> simp_all [p4123] <;> omega

theorem pat4231 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Contains σ p4231 ↔ A165542.contains4231 σ := by
  constructor
  · rintro ⟨f,hf,hp⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · exact (hp 3 1).2 (by decide)
    · exact (hp 1 2).2 (by decide)
    · exact (hp 2 0).2 (by decide)
  · rintro ⟨i,j,k,l,hij,hjk,hkl,hlj',hjk',hki'⟩
    refine ⟨![i,j,k,l], ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all <;> omega
    · intro x y
      fin_cases x <;> fin_cases y <;> simp_all [p4231] <;> omega

theorem countMatch (n : ℕ) : a n = A165542.patternCount n := by
  unfold a A165542.patternCount
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro σ
  simp only [Set.mem_ofPred_eq, pat4231, pat4123, and_comm]

theorem targetOfLocal
    (hlocal : ¬ ∃ (r N : ℕ) (p : ℕ → Polynomial ℤ),
      (∃ i∈Finset.range (r+1), p i≠0) ∧
      ∀ n≥N, ∑ i∈Finset.range (r+1), (p i).eval (n:ℤ)*(A165542.patternCount (n+i):ℤ)=0) :
    ¬ ∃ d : ℕ, ∃ c : Fin (d + 1) → Polynomial ℤ, (∃ i, c i ≠ 0) ∧
      ∀ n : ℕ, ∑ i : Fin (d + 1), (c i).eval (n : ℤ) * (a (n + i) : ℤ) = 0 := by
  rintro ⟨d,c,⟨i,hi⟩,h⟩
  let p (j : ℕ) : Polynomial ℤ := if hj : j < d+1 then c ⟨j,hj⟩ else 0
  have hp (j : Fin (d+1)) : p j.val = c j := by
    dsimp only [p]
    rw [dif_pos j.isLt]
  apply hlocal
  refine ⟨d,0,p,⟨i.val,Finset.mem_range.mpr i.isLt,by simpa only [hp] using hi⟩,?_⟩
  intro n _
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [hp, countMatch] using h n

end A165542OfficialBridge

theorem OMA.solution : type_of% @OMA.S_oeis_a165542.main := by
  exact A165542OfficialBridge.targetOfLocal A165542Connection.no_polynomial_recurrence_integer
