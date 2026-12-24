import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Core arithmetic step in the double diagonal range bound.
The interval displacement c is simultaneously bounded by its path length and
by the larger coordinate span. The two signed diagonal increments sum to 2c. -/
theorem doubleDiagonal_core
    (n m k A B w du dv U V c : ℤ)
    (hTail : A + B  ≤  n - m)
    (hdu : du  ≤  m - 1 - k + U)
    (hdv : dv  ≤  A + B + V)
    (hcoord : U + V = 2*c)
    (hcK : c  ≤  k) (hcW : c  ≤  w) :
    du + dv  ≤  n - 1 + w := by omega

/-- Counts the outside-P prefix and suffix cells, using disjointness. -/
theorem doubleDiagonal_tail_count {α : Type*} [DecidableEq α]
    (S P A B : Finset α)
    (hP : P  ⊆  S) (hA : A  ⊆  S) (hB : B  ⊆  S)
    (hPA : Disjoint P A) (hPB : Disjoint P B) (hAB : Disjoint A B) :
    P.card + A.card + B.card  ≤  S.card := by
  have hPAB : Disjoint (P ∪ A) B := by
    exact Finset.disjoint_union_left.mpr ⟨hPB,hAB⟩
  have hsub : (P ∪ A) ∪ B  ⊆  S :=
    Finset.union_subset (Finset.union_subset hP hA) hB
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hPAB,
      Finset.card_union_of_disjoint hPA] at hc
  exact hc

/-- Telescoping bound with an interval of length k excised from P.
The diagonal changes on the discarded two tails are at most their lengths;
the remaining signed increment is U. -/
theorem doubleDiagonal_P_telescope
    (m i j u0 ui uj ulast : ℤ) (hij : i  ≤  j)
    (h1 : ui-u0  ≤  i)
    (h2 : ulast-uj  ≤  m-1-j) :
    ulast-u0  ≤  m-1-(j-i)+(uj-ui) := by omega

/-- When the first/last P hits appear in the reverse order. -/
theorem doubleDiagonal_P_telescope_rev
    (m i j u0 ui uj ulast : ℤ) (hji : j  ≤  i)
    (h1 : uj-u0  ≤  j)
    (h2 : ulast-ui  ≤  m-1-i) :
    ulast-u0  ≤  m-1-(i-j)+(ui-uj) := by omega

/-- Signed increments along the two diagonals are twice a coordinate. -/
theorem doubleDiagonal_same_direction (ax ay bx byy : ℤ) :
    ((bx+byy)-(ax+ay))+((bx-byy)-(ax-ay))=2*(bx-ax) := by ring

theorem doubleDiagonal_reverse_direction (ax ay bx byy : ℤ) :
    ((ax+ay)-(bx+byy))+((bx-byy)-(ax-ay))=2*(ay-byy) := by ring

/-- Cardinality of the two Q tails relative to a simple P. This is the
actual finite-index formulation; no list slicing is necessary here. -/
theorem doubleDiagonal_fin_tail_count {α : Type*} [DecidableEq α]
    (S : Finset α) {m q : ℕ} (P : Fin m → α) (Q : Fin q → α)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hpS : ∀ i, P i  ∈  S) (hqS : ∀ i, Q i  ∈  S)
    (r s : Fin q) (hrs : r  ≤  s)
    (hLeft : ∀ i : Fin q, i < r → ∀ j : Fin m, Q i  ≠  P j)
    (hRight : ∀ i : Fin q, s < i → ∀ j : Fin m, Q i  ≠  P j) :
    m + r.val + (q-1-s.val)  ≤  S.card := by
  let PP : Finset α := Finset.univ.image P
  let A : Finset α := (Finset.Iio r).image Q
  let B : Finset α := (Finset.Ioi s).image Q
  have hPP : PP  ⊆  S := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact hpS i
  have hA : A  ⊆  S := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact hqS i
  have hB : B  ⊆  S := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact hqS i
  have hdPA : Disjoint PP A := by
    rw [Finset.disjoint_left]
    intro z hzP hzA
    obtain ⟨i,hi,hiEq⟩ := Finset.mem_image.mp hzP
    obtain ⟨j,hj,hjEq⟩ := Finset.mem_image.mp hzA
    exact hLeft j (Finset.mem_Iio.mp hj) i (hjEq.trans hiEq.symm)
  have hdPB : Disjoint PP B := by
    rw [Finset.disjoint_left]
    intro z hzP hzB
    obtain ⟨i,hi,hiEq⟩ := Finset.mem_image.mp hzP
    obtain ⟨j,hj,hjEq⟩ := Finset.mem_image.mp hzB
    exact hRight j (Finset.mem_Ioi.mp hj) i (hjEq.trans hiEq.symm)
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨i,hi,hiEq⟩ := Finset.mem_image.mp hzA
    obtain ⟨j,hj,hjEq⟩ := Finset.mem_image.mp hzB
    have heq := hQ (hiEq.trans hjEq.symm)
    subst j
    exact (not_lt_of_ge (le_trans hrs (le_of_lt (Finset.mem_Ioi.mp hj)))) (Finset.mem_Iio.mp hi)
  have hc := doubleDiagonal_tail_count S PP A B hPP hA hB hdPA hdPB hdAB
  have hcPP : PP.card = m := by simp [PP, Finset.card_image_of_injective _ hP]
  have hcA : A.card = r.val := by simp [A, Finset.card_image_of_injective _ hQ]
  have hcB : B.card = q-1-s.val := by simp [B, Finset.card_image_of_injective _ hQ]
  rw [hcPP,hcA,hcB] at hc
  exact hc

/-- Standalone graph construction matches the OMA side-relation on cells. -/
def doubleDiagonal_graph (S : Finset (ℤ × ℤ)) : SimpleGraph (ℤ × ℤ) where
  Adj a b := a  ∈  S ∧ b  ∈  S ∧ |a.1-b.1| + |a.2-b.2| = 1
  symm.symm a b h := by
    exact ⟨h.2.1,h.1,by simpa [abs_sub_comm b.1 a.1,abs_sub_comm b.2 a.2] using h.2.2⟩
  loopless.irrefl a h := by
    simpa using h.2.2

/-- The simple list path comes directly from Mathlib's verified cycle removal.
No hand-written shortest-list or tree proof is required. -/
theorem doubleDiagonal_path_exists (S : Finset (ℤ × ℤ)) {a b : ℤ × ℤ}
    (ha : a  ∈  S)
    (h : Relation.ReflTransGen (doubleDiagonal_graph S).Adj a b) :
    ∃ l : List (ℤ × ℤ), ∃ hne : l  ≠  [],
      l.Nodup ∧ l.IsChain (doubleDiagonal_graph S).Adj ∧
      l.head hne = a ∧ l.getLast hne = b ∧ ∀ z  ∈  l, z  ∈  S := by
  classical
  have hw : Nonempty ((doubleDiagonal_graph S).Walk a b) := by
    induction h with
    | refl => exact ⟨SimpleGraph.Walk.nil⟩
    | tail _ hab ih =>
        obtain ⟨w⟩ := ih
        exact ⟨w.concat hab⟩
  obtain ⟨w⟩ := hw
  let q := w.bypass
  have hchain := q.isChain_adj_support
  refine ⟨q.support,q.support_ne_nil,w.bypass_isPath.support_nodup,?_,?_,?_,?_⟩
  · exact hchain
  · exact q.head_support
  · exact q.getLast_support
  · exact hchain.induction (fun z => z  ∈  S) _ (fun _ _ e _ => e.2.1)
      (fun _ => by simpa using ha)

namespace OMA.DoubleDiagonal

abbrev Cell := ℤ × ℤ
def plus (z : Cell) : ℤ := z.1+z.2
def minus (z : Cell) : ℤ := z.1-z.2

def PathBound {m : ℕ} (P : Fin m → Cell) : Prop :=
  ∀ i j, |(P i).1-(P j).1| + |(P i).2-(P j).2|  ≤  |(i.val:ℤ)-j.val|

theorem pathBound_proj {m : ℕ} (P : Fin m → Cell) (h : PathBound P) (i j : Fin m) :
    |plus (P i)-plus (P j)|  ≤  |(i.val:ℤ)-j.val| ∧
    |minus (P i)-minus (P j)|  ≤  |(i.val:ℤ)-j.val| ∧
    |(P i).1-(P j).1|  ≤  |(i.val:ℤ)-j.val| ∧
    |(P i).2-(P j).2|  ≤  |(i.val:ℤ)-j.val| := by
  have he := h i j
  have hX := abs_nonneg ((P i).1-(P j).1)
  have hY := abs_nonneg ((P i).2-(P j).2)
  have h1 : |plus (P i)-plus (P j)|  ≤  |(P i).1-(P j).1|+|(P i).2-(P j).2| := by
    rw [show plus (P i)-plus (P j) = ((P i).1-(P j).1)+((P i).2-(P j).2) by unfold plus; ring]
    exact abs_add_le _ _
  have h2 : |minus (P i)-minus (P j)|  ≤  |(P i).1-(P j).1|+|(P i).2-(P j).2| := by
    rw [show minus (P i)-minus (P j) = ((P i).1-(P j).1)+(-((P i).2-(P j).2)) by unfold minus; ring]
    simpa only [abs_neg] using abs_add_le ((P i).1-(P j).1) (-((P i).2-(P j).2))
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem diagonal_range_paths (S : Finset Cell) {m q : ℕ}
    (hm : 0 < m) (hq : 0 < q)
    (P : Fin m → Cell) (Q : Fin q → Cell)
    (hp : Function.Injective P) (hqi : Function.Injective Q)
    (hpS : ∀ i, P i ∈ S) (hqS : ∀ i, Q i ∈ S)
    (hpB : PathBound P) (hqB : PathBound Q)
    (w : ℤ) (hw : 0  ≤  w)
    (hW : ∀ a ∈ S, ∀ b ∈ S, a.1-b.1 ≤ w ∧ a.2-b.2 ≤ w) :
    (plus (P ⟨m-1,by omega⟩)-plus (P ⟨0,hm⟩))+
    (minus (Q ⟨q-1,by omega⟩)-minus (Q ⟨0,hq⟩))  ≤  (S.card:ℤ)-1+w := by
  classical
  let P0 : Fin m := ⟨0,hm⟩
  let P1 : Fin m := ⟨m-1,by omega⟩
  let Q0 : Fin q := ⟨0,hq⟩
  let Q1 : Fin q := ⟨q-1,by omega⟩
  let I := (Finset.univ : Finset (Fin q)).filter (fun i => ∃ j, Q i=P j)
  change plus (P P1)-plus (P P0)+ (minus (Q Q1)-minus (Q Q0))  ≤  _
  by_cases hI : I.Nonempty
  · let r := I.min' hI
    let s := I.max' hI
    have hr : r ∈ I := Finset.min'_mem I hI
    have hs : s ∈ I := Finset.max'_mem I hI
    have hrs : r ≤ s := Finset.min'_le _ _ hs
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hs).2
    have hLeft : ∀ a : Fin q, a < r → ∀ b : Fin m, Q a ≠ P b := by
      intro a ha b hab
      have hmem : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hab⟩
      exact (not_lt_of_ge (Finset.min'_le I a hmem)) ha
    have hRight : ∀ a : Fin q, s < a → ∀ b : Fin m, Q a ≠ P b := by
      intro a ha b hab
      have hmem : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hab⟩
      exact (not_lt_of_ge (Finset.le_max' I a hmem)) ha
    have hcard := doubleDiagonal_fin_tail_count S P Q hp hqi hpS hqS r s hrs hLeft hRight
    have hQr := (pathBound_proj Q hqB r Q0).2.1
    have hQs := (pathBound_proj Q hqB Q1 s).2.1
    have hQr' : minus (Q r)-minus (Q Q0) ≤ (r.val:ℤ) := by
      have he : |(r.val:ℤ)-Q0.val|=(r.val:ℤ) := by simp [Q0,abs_of_nonneg]
      rw [he] at hQr
      exact le_trans (le_abs_self _) hQr
    have hQs' : minus (Q Q1)-minus (Q s) ≤ (q:ℤ)-1-(s.val:ℤ) := by
      have he : |(Q1.val:ℤ)-s.val|=(q:ℤ)-1-(s.val:ℤ) := by
        dsimp [Q1]; rw [abs_of_nonneg (by omega)]; omega
      rw [he] at hQs
      exact le_trans (le_abs_self _) hQs
    have hdv : minus (Q Q1)-minus (Q Q0) ≤ (r.val:ℤ)+((q:ℤ)-1-s.val)+
        (minus (P j)-minus (P i)) := by
      rw [hi] at hQr'
      rw [hj] at hQs'
      omega
    have hTail : (r.val:ℤ)+((q:ℤ)-1-s.val) ≤ (S.card:ℤ)-m := by
      have hsval := s.isLt
      omega
    have hpre (a : Fin m) : plus (P a)-plus (P P0) ≤ (a.val:ℤ) := by
      have hh := (pathBound_proj P hpB a P0).1
      have he : |(a.val:ℤ)-P0.val|=(a.val:ℤ) := by simp [P0,abs_of_nonneg]
      rw [he] at hh
      exact le_trans (le_abs_self _) hh
    have hpost (a : Fin m) : plus (P P1)-plus (P a) ≤ (m:ℤ)-1-a.val := by
      have hh := (pathBound_proj P hpB P1 a).1
      have he : |(P1.val:ℤ)-a.val|=(m:ℤ)-1-(a.val:ℤ) := by
        dsimp [P1]; rw [abs_of_nonneg (by omega)]; omega
      rw [he] at hh
      exact le_trans (le_abs_self _) hh
    rcases le_total i j with hij|hji
    · have hk := (pathBound_proj P hpB j i).2.2.1
      rw [abs_of_nonneg (show 0 ≤ (j.val:ℤ)-i.val by omega)] at hk
      have hc := le_trans (le_abs_self _) hk
      have hw' := (hW (P j) (hpS j) (P i) (hpS i)).1
      have he := doubleDiagonal_same_direction (P i).1 (P i).2 (P j).1 (P j).2
      change plus (P j)-plus (P i)+ (minus (P j)-minus (P i))=2*((P j).1-(P i).1) at he
      have hp1 := hpre i
      have hp2 := hpost j
      omega
    · have hk := (pathBound_proj P hpB i j).2.2.2
      rw [abs_of_nonneg (show 0 ≤ (i.val:ℤ)-j.val by omega)] at hk
      have hc := le_trans (le_abs_self _) hk
      have hw' := (hW (P i) (hpS i) (P j) (hpS j)).2
      have he := doubleDiagonal_reverse_direction (P i).1 (P i).2 (P j).1 (P j).2
      change plus (P i)-plus (P j)+(minus (P j)-minus (P i))=2*((P i).2-(P j).2) at he
      have hp1 := hpre j
      have hp2 := hpost i
      omega
  · let PP := (Finset.univ : Finset (Fin m)).image P
    let QQ := (Finset.univ : Finset (Fin q)).image Q
    have hdisj : Disjoint PP QQ := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hz
      obtain ⟨j,hj,he'⟩ := Finset.mem_image.mp hz'
      exact hI ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,he'.trans he.symm⟩⟩
    have hsub : PP∪QQ ⊆ S := Finset.union_subset
      (fun z hz => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz; exact hpS i)
      (fun z hz => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz; exact hqS i)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have hPP : PP.card=m := by simp [PP,Finset.card_image_of_injective _ hp]
    have hQQ : QQ.card=q := by simp [QQ,Finset.card_image_of_injective _ hqi]
    rw [hPP,hQQ] at hcard
    have hP' := (pathBound_proj P hpB P1 P0).1
    have hQ' := (pathBound_proj Q hqB Q1 Q0).2.1
    have heP : |(P1.val:ℤ)-P0.val|=(m:ℤ)-1 := by dsimp [P0,P1]; rw [abs_of_nonneg (by omega)]; omega
    have heQ : |(Q1.val:ℤ)-Q0.val|=(q:ℤ)-1 := by dsimp [Q0,Q1]; rw [abs_of_nonneg (by omega)]; omega
    rw [heP] at hP'
    rw [heQ] at hQ'
    have he1 := le_trans (le_abs_self _) hP'
    have he2 := le_trans (le_abs_self _) hQ'
    omega
end OMA.DoubleDiagonal

namespace OMA.DoubleDiagonal

theorem path_bound_of_step {m : ℕ} (P : Fin m → Cell)
    (hs : ∀ i j : Fin m, j.val=i.val+1 →
      |(P i).1-(P j).1|+|(P i).2-(P j).2| ≤ 1) : PathBound P := by
  have hforward : ∀ k : ℕ, ∀ i j : Fin m, j.val=i.val+k →
      |(P i).1-(P j).1|+|(P i).2-(P j).2| ≤ (k:ℤ) := by
    intro k
    induction k with
    | zero =>
      intro i j hj
      have he : i=j := Fin.ext (by omega)
      subst j
      simp
    | succ k ih =>
      intro i j hj
      let v : Fin m := ⟨i.val+k,by omega⟩
      have hv : v.val=i.val+k := rfl
      have ht := ih i v hv
      have hstep := hs v j (by omega)
      have hx : |(P i).1-(P j).1| ≤ |(P i).1-(P v).1|+|(P v).1-(P j).1| := by
        rw [show (P i).1-(P j).1=((P i).1-(P v).1)+((P v).1-(P j).1) by ring]
        exact abs_add_le _ _
      have hy : |(P i).2-(P j).2| ≤ |(P i).2-(P v).2|+|(P v).2-(P j).2| := by
        rw [show (P i).2-(P j).2=((P i).2-(P v).2)+((P v).2-(P j).2) by ring]
        exact abs_add_le _ _
      omega
  intro i j
  rcases le_total i.val j.val with h|h
  · have hh := hforward (j.val-i.val) i j (by omega)
    rw [abs_of_nonpos (show (i.val:ℤ)-j.val  ≤  0 by omega)]
    omega
  · have hh := hforward (i.val-j.val) j i (by omega)
    rw [abs_sub_comm (P i).1 (P j).1,abs_sub_comm (P i).2 (P j).2, abs_of_nonneg (show 0  ≤  (i.val:ℤ)-j.val by omega)]
    omega

end OMA.DoubleDiagonal

namespace OMA.DoubleDiagonal

theorem path_exists_fin (S : Finset Cell) {a b : Cell}
    (ha : a ∈ S) (h : Relation.ReflTransGen (doubleDiagonal_graph S).Adj a b) :
    ∃ (m : ℕ) (hm : 0 < m) (P : Fin m → Cell),
      Function.Injective P ∧ (∀ i, P i ∈ S) ∧ PathBound P ∧
      P ⟨0,hm⟩=a ∧ P ⟨m-1,by omega⟩=b := by
  obtain ⟨l,hne,hnd,hchain,hfirst,hlast,hmem⟩ := doubleDiagonal_path_exists S ha h
  have hm : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨l.length,hm,l.get,hnd.injective_get,?_,?_,?_,?_⟩
  · intro i
    exact hmem _ (List.getElem_mem i.isLt)
  · apply path_bound_of_step
    intro i j hj
    have he := (List.isChain_iff_getElem.mp hchain) i.val (by omega)
    have heq : j=⟨i.val+1,by omega⟩ := Fin.ext hj
    rw [heq]
    exact le_of_eq he.2.2
  · rw [List.head_eq_getElem] at hfirst
    exact hfirst
  · rw [List.getLast_eq_getElem] at hlast
    exact hlast

theorem diagonal_range_connected (S : Finset Cell)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (doubleDiagonal_graph S).Adj a b)
    (a b c d : Cell) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (w : ℤ) (hw : 0  ≤  w) (hW : ∀ a ∈ S, ∀ b ∈ S, a.1-b.1 ≤ w ∧ a.2-b.2 ≤ w) :
    plus b-plus a+(minus d-minus c) ≤ (S.card:ℤ)-1+w := by
  obtain ⟨m,hm,P,hP,hPS,hPB,hPa,hPb⟩ := path_exists_fin S ha (hconn a ha b hb)
  obtain ⟨q,hq,Q,hQ,hQS,hQB,hQc,hQd⟩ := path_exists_fin S hc (hconn c hc d hd)
  have hbd := diagonal_range_paths S hm hq P Q hP hQ hPS hQS hPB hQB w hw hW
  rwa [hPa,hPb,hQc,hQd] at hbd

end OMA.DoubleDiagonal

namespace OMA.DoubleDiagonal

theorem span_witness (S : Finset Cell) (hne : S.Nonempty) (f : Cell → ℤ) :
    ∃ a ∈ S, ∃ b ∈ S, (∀ z ∈ S, f a ≤ f z ∧ f z ≤ f b) ∧
      ((S.image f).card:ℤ) ≤ f b-f a+1 := by
  classical
  let T := S.image f
  have hT : T.Nonempty := hne.image f
  let m := T.min' hT
  let M := T.max' hT
  have hm : m  ∈  T := Finset.min'_mem T hT
  have hM : M  ∈  T := Finset.max'_mem T hT
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
  obtain ⟨b,hb,he'⟩ := Finset.mem_image.mp hM
  have hB : ∀ z ∈ S, f a ≤ f z ∧ f z ≤ f b := by
    intro z hz
    have hz' : f z ∈ T := Finset.mem_image_of_mem f hz
    exact ⟨he.trans_le (Finset.min'_le T _ hz'),(Finset.le_max' T _ hz').trans_eq he'.symm⟩
  have hsub : T ⊆ Finset.Icc (f a) (f b) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr (hB z hz)
  have hcard := Finset.card_le_card hsub
  have hl := (hB a ha).2
  have hcard' := @Int.card_Icc_of_le (f a) (f b) (by omega)
  refine ⟨a,ha,b,hb,hB,?_⟩
  change (T.card:ℤ) ≤ _
  omega

theorem double_diagonal_width (S : Finset Cell) (hne : S.Nonempty)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (doubleDiagonal_graph S).Adj a b) :
    ∃ (v : Bool) (a b : Cell), a ∈ S ∧ b ∈ S ∧
      (let f : Cell→ℤ := fun z => if v then z.2 else z.1
       (∀ z ∈ S, f a ≤ f z ∧ f z ≤ f b) ∧
       ((S.image plus).card:ℤ)+((S.image minus).card:ℤ)-(S.card:ℤ)-1 ≤ f b-f a) := by
  classical
  obtain ⟨a,ha,b,hb,hAB,hABc⟩ := span_witness S hne plus
  obtain ⟨c,hc,d,hd,hCD,hCDc⟩ := span_witness S hne minus
  obtain ⟨x,hx,y,hy,hXY,hXYc⟩ := span_witness S hne Prod.fst
  obtain ⟨u,hu,v,hv,hUV,hUVc⟩ := span_witness S hne Prod.snd
  let w := max (y.1-x.1) (v.2-u.2)
  have hw : 0  ≤  w := by
    have h := (hXY x hx).2
    exact le_trans (by omega : 0 ≤ y.1-x.1) (le_max_left _ _)
  have hW : ∀ a ∈ S, ∀ b ∈ S, a.1-b.1 ≤ w ∧ a.2-b.2 ≤ w := by
    intro a ha b hb
    have h1 := (hXY a ha).2
    have h2 := (hXY b hb).1
    have h3 := (hUV a ha).2
    have h4 := (hUV b hb).1
    exact ⟨le_trans (by omega : a.1-b.1 ≤ y.1-x.1) (le_max_left _ _),
      le_trans (by omega : a.2-b.2 ≤ v.2-u.2) (le_max_right _ _)⟩
  have hbound := diagonal_range_connected S hconn a b c d ha hb hc hd w hw hW
  have hfinal : ((S.image plus).card:ℤ)+((S.image minus).card:ℤ)-(S.card:ℤ)-1 ≤ w := by omega
  rcases le_total (y.1-x.1) (v.2-u.2) with h|h
  · refine ⟨true,u,v,hu,hv,?_⟩
    simp only [if_true]
    exact ⟨hUV, by simpa [w,max_eq_right h] using hfinal⟩
  · refine ⟨false,x,y,hx,hy,?_⟩
    simp only [if_false]
    exact ⟨hXY,by simpa [w,max_eq_left h] using hfinal⟩

end OMA.DoubleDiagonal

namespace OMA.DoubleDiagonal

theorem full_width_axis (S : Finset Cell)
    (hconn : ∀ a∈S, ∀ b∈S, Relation.ReflTransGen (doubleDiagonal_graph S).Adj a b)
    (a b : Cell) (ha : a∈S) (hb : b∈S)
    (v : Bool)
    (hspan : (if v then b.2-a.2 else b.1-a.1)=(S.card:ℤ)-1) :
    ∀ z∈S, (if v then z.1 else z.2)=(if v then a.1 else a.2) := by
  classical
  obtain ⟨m,hm,P,hP,hPS,hPB,hPa,hPb⟩ := path_exists_fin S ha (hconn a ha b hb)
  let PP := (Finset.univ : Finset (Fin m)).image P
  have hPP : PP.card=m := by simp [PP,Finset.card_image_of_injective _ hP]
  have hsub : PP⊆S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hPS i
  have hle := Finset.card_le_card hsub
  rw [hPP] at hle
  let P0 : Fin m := ⟨0,hm⟩
  let P1 : Fin m := ⟨m-1,by omega⟩
  have hbal := hPB P1 P0
  have he : |(P1.val:ℤ)-P0.val|=(m:ℤ)-1 := by dsimp [P0,P1]; rw [abs_of_nonneg (by omega)]; omega
  rw [he] at hbal
  change P P0=a at hPa
  change P P1=b at hPb
  rw [hPa,hPb] at hbal
  cases v
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true] at hspan ⊢
    have hX := le_abs_self (b.1-a.1)
    have hY := le_abs_self (b.2-a.2)
    have hnX := abs_nonneg (b.1-a.1)
    have hnY := abs_nonneg (b.2-a.2)
    have hmS : m=S.card := by omega
    have hEq : PP=S := Finset.eq_of_subset_of_card_le hsub (by rw [hPP,hmS])
    intro z hz
    rw [← hEq] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hl := hPB i P0
    have hr := hPB P1 i
    have heL : |(i.val:ℤ)-P0.val|=(i.val:ℤ) := by simp [P0,abs_of_nonneg]
    have heR : |(P1.val:ℤ)-i.val|=(m:ℤ)-1-i.val := by dsimp [P1]; rw [abs_of_nonneg (by omega)]; omega
    rw [heL,hPa] at hl
    rw [heR,hPb] at hr
    have hx1 := le_abs_self ((P i).1-a.1)
    have hx2 := le_abs_self (b.1-(P i).1)
    have hy1 := le_abs_self ((P i).2-a.2)
    have hy2 := le_abs_self (b.2-(P i).2)
    have hn1 := abs_nonneg ((P i).1-a.1)
    have hn2 := abs_nonneg (b.1-(P i).1)
    have hn3 := abs_nonneg ((P i).2-a.2)
    have hn4 := abs_nonneg (b.2-(P i).2)
    have hxneg := neg_le_abs ((P i).1-a.1)
    have hyneg := neg_le_abs ((P i).2-a.2)
    omega

end OMA.DoubleDiagonal

namespace OMA.DoubleDiagonal

theorem combined_small_defect (p : ℕ) (S : Finset Cell)
    (hp : 5 ≤ p) (hcard : S.card=p) (hne : S.Nonempty)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (doubleDiagonal_graph S).Adj a b)
    (hboard : ∀ z ∈ S, 0 ≤ z.1 ∧ z.1<(p:ℤ) ∧ 0 ≤ z.2 ∧ z.2<(p:ℤ))
    (hrep : ∀ v : Bool, (S.image (fun z=>if v then z.1+z.2 else z.1-z.2)).card < p)
    (hsmall : let k := (p-(S.image plus).card)+(p-(S.image minus).card)
      2*k*k+6*k < p ∨ 10*k+2 < p ∨ (p=13∧k=2)) :
    ∃ (v : Bool) (d : ℕ), 0 < d ∧
      (2*d*d+6*d < p ∨ 10*d+2 < p ∨ (p=13∧d=2)) ∧
      ∃ a ∈ S, ∃ b ∈ S,
        let f : Cell→ℤ := fun z=>if v then z.2 else z.1
        f b-f a=(p:ℤ)-d-1 ∧ ∀ z ∈ S, f a≤f z ∧ f z≤f b := by
  classical
  obtain ⟨v,a,b,ha,hb,he⟩ := double_diagonal_width S hne hconn
  let f : Cell→ℤ := fun z=>if v then z.2 else z.1
  change (∀ z ∈ S, f a≤f z ∧ f z≤f b) ∧
      ((S.image plus).card:ℤ)+((S.image minus).card:ℤ)-(S.card:ℤ)-1≤f b-f a at he
  let k := (p-(S.image plus).card)+(p-(S.image minus).card)
  let d := p-(f b-f a).toNat-1
  have hplus : (S.image plus).card < p := hrep true
  have hminus : (S.image minus).card < p := hrep false
  have hnonneg : 0≤f b-f a := by have h := (he.1 a ha).2; omega
  have hmax : f b-f a < (p:ℤ) := by
    have ha' := hboard a ha
    have hb' := hboard b hb
    cases v <;> simp [f] <;> omega
  have hdeq : f b-f a=(p:ℤ)-d-1 := by
    dsimp [d]
    omega
  have hdpos : 0 < d := by
    by_contra! hd
    have hsp : (if v then b.2-a.2 else b.1-a.1)=(S.card:ℤ)-1 := by
      have hh : f b-f a=(p:ℤ)-1 := by omega
      cases v <;> simp [f] at hh ⊢ <;> omega
    have hconst := full_width_axis S hconn a b ha hb v hsp
    have hi : Set.InjOn plus (S : Set Cell) := by
      intro x hx y hy hab
      have hx' := hconst x hx
      have hy' := hconst y hy
      unfold plus at hab
      cases v <;> simp at hx' hy' <;> exact Prod.ext (by omega) (by omega)
    have h := Finset.card_image_iff.mpr hi
    omega
  have hdk : d ≤ k := by
    have hL := he.2
    dsimp [k]; omega
  change 2*k*k+6*k < p ∨ 10*k+2 < p ∨ (p=13∧k=2) at hsmall
  refine ⟨v,d,hdpos,?_,a,ha,b,hb,hdeq,he.1⟩
  rcases hsmall with h|h|⟨h13,hk2⟩
  · left
    have hm : d*d ≤ k*k := Nat.mul_le_mul hdk hdk
    nlinarith
  · right; left; omega
  · by_cases hd2 : d=2
    · right; right; exact ⟨h13,hd2⟩
    · right; left; omega

end OMA.DoubleDiagonal


theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p s hp hs hc hb hr hsmall
  exact OMA.DoubleDiagonal.combined_small_defect p s hp hs hc.1 hc.2 hb hr hsmall
