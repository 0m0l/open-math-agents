import OMAStatements.S_mo_306039
import Mathlib

open OMA.S_mo_306039

namespace OMA.P_mo_306039

variable {n N : Nat}

def flip (r : Fin n → Bool) (b : Bool) (x : Fin n) : Bool :=
  if b then r x else !(r x)

lemma sg_flip (w : Fin n → Int) (r : Fin n → Bool) (l : List (Fin n)) :
    signedSumList w l (flip r false) = -signedSumList w l r := by
  induction l with
  | nil => simp [signedSumList]
  | cons x xs ih =>
    simp only [signedSumList, ih, flip]
    by_cases hx : r x = true
    · simp [hx]; omega
    · have hf : r x = false := by simpa using hx
      simp [hf]; omega

lemma sg_diff (w : Fin n → Int) (r : Fin n → Bool) (l : List (Fin n)) :
    signedSumList w l r = sumList w l r - sumList w l (fun x => !r x) := by
  induction l with
  | nil => simp [signedSumList, sumList]
  | cons x xs ih =>
    simp only [signedSumList, sumList, ih]
    by_cases hx : r x = true
    · simp [hx]; omega
    · have hf : r x = false := by simpa using hx
      simp [hf]; omega

lemma agree (w : Fin n → Int) (l : List (Fin n)) (a b : Fin n → Bool)
    (h : ∀ x ∈ l, a x = b x) :
    countList l a = countList l b ∧ signedSumList w l a = signedSumList w l b := by
  induction l with
  | nil => simp [countList, signedSumList]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (fun v hv => h v (by simp [hv]))
    simp [countList, signedSumList, hx, hh.1, hh.2]

lemma app (w : Fin n → Int) (a : Fin n → Bool) (l m : List (Fin n)) :
    countList (l ++ m) a = countList l a + countList m a ∧
    signedSumList w (l ++ m) a = signedSumList w l a + signedSumList w m a ∧
    absSumList w (l ++ m) = absSumList w l + absSumList w m := by
  induction l with
  | nil => simp [countList, signedSumList, absSumList]
  | cons x xs ih =>
    simp [countList, signedSumList, absSumList, ih.1, ih.2.1, ih.2.2, add_assoc]

lemma perm_stats (w : Fin n → Int) (a : Fin n → Bool) {l m : List (Fin n)}
    (h : l.Perm m) :
    countList l a = countList m a ∧ signedSumList w l a = signedSumList w m a ∧
    absSumList w l = absSumList w m := by
  induction h with
  | nil => simp
  | cons x h ih => simp [countList, signedSumList, absSumList, ih.1, ih.2.1, ih.2.2]
  | swap x y l => simp [countList, signedSumList, absSumList, add_left_comm]
  | trans h₁ h₂ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.1.trans ih₂.2.1, ih₁.2.2.trans ih₂.2.2⟩

lemma step_dp (w : Fin (2*N) → Int) (r : Fin (2*N) → Bool)
    (C : List (Fin (2*N))) (cs : List (List (Fin (2*N)))) (k : Nat) (s : Int) :
    dpReach (compSummaries w r (C::cs)) k s = true ↔
    ∃ b : Bool, ∃ j : Nat, ∃ t : Int,
      dpReach (compSummaries w r cs) j t = true ∧
      k = countList C (flip r b) + j ∧ s = signedSumList w C (flip r b) + t := by
  simp only [compSummaries, List.map_cons, dpReach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, compSummary]
  constructor
  · rintro (⟨hk, h⟩ | ⟨hk, h⟩)
    · exact ⟨true, k - countList C r, s - signedSumList w C r, h, by change k = countList C r + _; omega, by change s = signedSumList w C r + _; omega⟩
    · exact ⟨false, k - countList C (fun x => !r x), s + signedSumList w C r, h, by change k = countList C (fun x => !r x) + _; omega, by rw [sg_flip]; omega⟩
  · rintro ⟨b,j,t,h,hk,hs⟩
    cases b
    · right
      change k = countList C (fun x => !r x) + j at hk
      rw [sg_flip] at hs
      refine ⟨by omega, ?_⟩
      have hj : k - countList C (fun x => !r x) = j := by omega
      have ht : s + signedSumList w C r = t := by omega
      rw [hj, ht]
      exact h
    · left
      change k = countList C r + j at hk
      change s = signedSumList w C r + t at hs
      refine ⟨by omega, ?_⟩
      have hj : k - countList C r = j := by omega
      have ht : s - signedSumList w C r = t := by omega
      rw [hj, ht]
      exact h

def Aligned (r a : Fin n → Bool) (cs : List (List (Fin n))) : Prop :=
  ∀ C ∈ cs, ∃ b : Bool, ∀ v ∈ C, a v = flip r b v

lemma dp_spec (w : Fin (2*N) → Int) (r : Fin (2*N) → Bool)
    (cs : List (List (Fin (2*N))))
    (hd : cs.Pairwise (fun C E => ∀ v, v ∈ C → v ∉ E)) (k : Nat) (s : Int) :
    dpReach (compSummaries w r cs) k s = true ↔
    ∃ a, Aligned r a cs ∧ countList cs.flatten a = k ∧ signedSumList w cs.flatten a = s := by
  classical
  induction cs generalizing k s with
  | nil =>
    simp only [compSummaries, List.map_nil, dpReach, decide_eq_true_eq, Aligned, List.not_mem_nil, false_implies, implies_true, List.flatten_nil, countList, signedSumList, true_and]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨r,rfl,rfl⟩
    · rintro ⟨a,hk,hs⟩
      exact ⟨hk.symm,hs.symm⟩
  | cons C cs ih =>
    obtain ⟨hd₁,hd₂⟩ := List.pairwise_cons.mp hd
    rw [step_dp]
    constructor
    · rintro ⟨b,j,t,h,hk,hs⟩
      obtain ⟨a,ha,hj,ht⟩ := (ih hd₂ j t).mp h
      let A := fun v => if v ∈ C then flip r b v else a v
      have hC : ∀ v ∈ C, A v = flip r b v := by intro v hv; simp [A,hv]
      have hcs : ∀ v ∈ cs.flatten, A v = a v := by
        intro v hv
        obtain ⟨E,hE,hvE⟩ := List.mem_flatten.mp hv
        have hn : v ∉ C := fun hc => hd₁ E hE v hc hvE
        simp [A,hn]
      have hL := agree w C A (flip r b) hC
      have hR := agree w cs.flatten A a hcs
      refine ⟨A, ?_, ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact ⟨b,hC⟩
        · obtain ⟨d,hh⟩ := ha E hE
          exact ⟨d,fun v hv => (hcs v (List.mem_flatten.mpr ⟨E,hE,hv⟩)).trans (hh v hv)⟩
      · rw [List.flatten_cons, (app w A C cs.flatten).1, hL.1,hR.1,hj,hk]
      · rw [List.flatten_cons, (app w A C cs.flatten).2.1, hL.2,hR.2,ht,hs]
    · rintro ⟨a,ha,hk,hs⟩
      obtain ⟨b,hb⟩ := ha C (by simp)
      have hL := agree w C a (flip r b) hb
      refine ⟨b,countList cs.flatten a,signedSumList w cs.flatten a, (ih hd₂ _ _).mpr ⟨a,fun E hE => ha E (by simp [hE]),rfl,rfl⟩, ?_, ?_⟩
      · rw [← hL.1, ← (app w a C cs.flatten).1]; exact hk.symm
      · rw [← hL.2, ← (app w a C cs.flatten).2.1]; exact hs.symm

lemma path_eq {P : List (Fin n × Fin n)} {r a : Fin n → Bool}
    (hr : ProperColoring P r) (ha : ProperColoring P a) {u v : Fin n} (h : Path P u v) :
    (a u = r u ↔ a v = r v) := by
  induction h with
  | refl => rfl
  | @step u v z e p ih =>
    have he : (a u ≠ a v) ∧ (r u ≠ r v) := by
      rcases e with e | e
      · exact ⟨ha _ e,hr _ e⟩
      · exact ⟨Ne.symm (ha _ e),Ne.symm (hr _ e)⟩
    rw [← ih]
    rcases he with ⟨h₁,h₂⟩
    cases hau : a u <;> cases hav : a v <;> cases hru : r u <;> cases hrv : r v <;> simp_all

lemma align_iff {P : List (Fin (2*N) × Fin (2*N))} (D : CompDecomp P)
    {r a : Fin (2*N) → Bool} (hr : ProperColoring P r) :
    Aligned r a D.comps ↔ ProperColoring P a := by
  constructor
  · intro h e he
    have hx : e.1 ∈ D.comps.flatten := D.perm.mem_iff.mpr (List.mem_finRange _)
    obtain ⟨C,hC,hxC⟩ := List.mem_flatten.mp hx
    have hyC := D.closed C hC e.1 e.2 (Or.inl he) hxC
    obtain ⟨b,hb⟩ := h C hC
    have hn := hr e he
    rw [hb _ hxC,hb _ hyC]
    cases b <;> simpa [flip] using hn
  · intro h C hC
    by_cases hnil : C = []
    · subst C; exact ⟨true,by simp⟩
    · obtain ⟨x,hx⟩ : ∃ x, x ∈ C := by cases C <;> simp_all
      by_cases he : a x = r x
      · exact ⟨true,fun v hv => (path_eq hr h (D.connected C hC x hx v hv)).mp he⟩
      · refine ⟨false,fun v hv => ?_⟩
        have hn := mt (path_eq hr h (D.connected C hC x hx v hv)).mpr he
        cases hav : a v <;> cases hrv : r v <;> simp_all [flip]

lemma bounds (w : Fin n → Int) (a : Fin n → Bool) (l : List (Fin n)) :
    countList l a ≤ l.length ∧ -(absSumList w l : Int) ≤ signedSumList w l a ∧
    signedSumList w l a ≤ (absSumList w l : Int) := by
  induction l with
  | nil => simp [countList, signedSumList, absSumList]
  | cons x xs ih =>
    obtain ⟨hc,hl,hu⟩ := ih
    have h₁ := neg_abs_le (w x)
    have h₂ := le_abs_self (w x)
    cases hax : a x <;> simp [countList,signedSumList,absSumList,hax] <;> omega

lemma weight_bound (w : Fin n → Int) (l : List (Fin n)) :
    absSumList w l ≤ l.length * maxAbsList w l := by
  induction l with
  | nil => simp [absSumList]
  | cons x xs ih =>
    simp only [List.length_cons, absSumList, maxAbsList, Nat.succ_mul]
    have h := Nat.mul_le_mul_left xs.length (le_max_right (w x).natAbs (maxAbsList w xs))
    have h' := le_max_left (w x).natAbs (maxAbsList w xs)
    omega

end OMA.P_mo_306039

open OMA.P_mo_306039

theorem OMA.solution : type_of% @OMA.S_mo_306039.main := by
  constructor
  · intro N w P h ⟨A, hA⟩
    exact h ⟨A,hA.2.2⟩
  · intro N w P D r hr
    refine ⟨?_,?_,?_⟩
    · rw [dp_spec w r _ D.disjoint]
      simp only [ValidPartition]
      constructor
      · rintro ⟨a,ha,hk,hs⟩
        have hp := perm_stats w a D.perm
        refine ⟨a, hp.1.symm.trans hk, ?_, (align_iff D hr).mp ha⟩
        rw [hp.2.1, sg_diff] at hs
        omega
      · rintro ⟨a,hk,hs,ha⟩
        have hp := perm_stats w a D.perm
        exact ⟨a,(align_iff D hr).mpr ha,hp.1.trans hk,by rw [hp.2.1,sg_diff,hs,sub_self]⟩
    · intro i k s h
      obtain ⟨a,ha,hk,hs⟩ := (dp_spec w r _ (D.disjoint.sublist (List.drop_sublist i D.comps)) k s).mp h
      have hsplit := List.take_append_drop i D.comps
      have hflat : (D.comps.take i).flatten ++ (D.comps.drop i).flatten = D.comps.flatten := by rw [← List.flatten_append,hsplit]
      have hlen := D.perm.length_eq
      rw [← hflat, List.length_append, List.length_finRange] at hlen
      have hp := (perm_stats w a D.perm).2.2
      rw [← hflat,(app w a _ _).2.2] at hp
      obtain ⟨hb,hl,hu⟩ := bounds w a (D.comps.drop i).flatten
      unfold totalAbsWeight
      omega
    · have h := weight_bound w (List.finRange (2*N))
      unfold totalAbsWeight maxAbsWeight
      rw [List.length_finRange] at h
      apply Nat.mul_le_mul_left
      calc
        2 * absSumList w (List.finRange (2*N)) + 1 ≤ 2 * ((2*N) * maxAbsList w (List.finRange (2*N))) + 1 := by omega
        _ = 4 * N * maxAbsList w (List.finRange (2*N)) + 1 := by ring
