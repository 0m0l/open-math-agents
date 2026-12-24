import OMAReductions.R_oeis_a259544_R2
import Mathlib

/-!
# Separate two additive obstructions for A259544

After subtracting the minimum and removing zero, a positive core has two spectra:
the old means, and the means with zero adjoined (same numerator, next denominator).
Both are internally injective and the two are disjoint. Split the search for
a forbidden coincidence according to additive dissociativity. Before this split,
eliminate balanced and adjacent-length disjoint relations. The hypotheses involve
no minimum or unbounded optimization, just subsets of an explicit finite interval.

Credit: @theopavlove
-/

namespace OMA.R_oeis_a259544_R2_H1_R2

open OMA.S_oeis_a259544 Finset

/-- A dissociated positive core. Distinct means within the ordinary spectrum are
given. Find a collision involving the compressed spectrum. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, 4 ≤ s.card →
    (∀ x ∈ s, 0 < x ∧ x+1 < 2^s.card) → hasDistinctMeans s →
    (∀ u v : Finset ℕ, u ⊆ s → v ⊆ s → Disjoint u v → u.Nonempty → v.Nonempty →
      (∑ z ∈ u, z) ≠ ∑ z ∈ v, z) →
    ∃ u v : Finset ℕ, u ⊆ s ∧ v ⊆ s ∧ u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      ((∑ z ∈ u, z) * v.card = (∑ z ∈ v, z) * (u.card+1) ∨
       (∑ z ∈ u, z) * (v.card+1) = (∑ z ∈ v, z) * (u.card+1))

/-- The complementary additive regime comes with a disjoint relation of
different lengths. It is enough to treat a gap of at least two. -/
def H2 : Prop :=
  ∀ s : Finset ℕ, 4 ≤ s.card →
    (∀ x ∈ s, 0 < x ∧ x+1 < 2^s.card) → hasDistinctMeans s →
    (∀ a b : Finset ℕ, a ⊆ s → b ⊆ s → Disjoint a b → a.Nonempty → b.Nonempty →
      (∑ z ∈ a, z) = (∑ z ∈ b, z) → a.card+1 ≠ b.card) →
    (∃ a b : Finset ℕ, a ⊆ s ∧ b ⊆ s ∧ Disjoint a b ∧ a.Nonempty ∧ b.Nonempty ∧
      (∑ z ∈ a, z) = (∑ z ∈ b, z) ∧ a.card+2 ≤ b.card) →
    ∃ u v : Finset ℕ, u ⊆ s ∧ v ⊆ s ∧ u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      ((∑ z ∈ u, z) * v.card = (∑ z ∈ v, z) * (u.card+1) ∨
       (∑ z ∈ u, z) * (v.card+1) = (∑ z ∈ v, z) * (u.card+1))

/-- An elementary superincreasing construction makes the infimum nonempty. -/
lemma grow (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ (∀ x ∈ s, 0 < x) ∧ hasDistinctMeans s := by
  induction n with
  | zero =>
    refine ⟨∅,rfl,by simp,?_⟩
    intro u v hu hv
    simp_all
  | succ n ih =>
    obtain ⟨s,cs,pos,good⟩ := ih
    let M := ∑ z ∈ s, z
    let x := M*(n+1)+1
    have bound (u : Finset ℕ) (h : u ⊆ s) (k : ℕ) (hk : k ≤ n+1) :
        (∑ z ∈ u, z)*k < x := by
      have l : (∑ z ∈ u, z) ≤ M := sum_le_sum_of_subset h
      exact Nat.lt_succ_of_le (Nat.mul_le_mul l hk)
    have fresh : x ∉ s := by
      intro hx
      have h := bound {x} (singleton_subset_iff.mpr hx) 1 (by omega)
      simp at h
    have size : (insert x s).card = n+1 := by rw [card_insert_of_notMem fresh,cs]
    refine ⟨insert x s,size,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact Nat.succ_pos _
      · exact pos z hz
    intro u v hu hv nu nv eq
    have old {w : Finset ℕ} (hw : w ⊆ insert x s) (a : x ∉ w) : w ⊆ s := by
      intro z hz
      exact (mem_insert.mp (hw hz)).resolve_left (fun e => a (e ▸ hz))
    have side {w : Finset ℕ} (hw : w ⊆ insert x s) (a : x ∈ w)
        {k : ℕ} (hk : 0 < k) (lk : k ≤ n+1) :
        x*k ≤ (∑ z ∈ w, z)*k ∧ (∑ z ∈ w, z)*k < x*(k+1) := by
      have sub : w.erase x ⊆ s := by
        intro z hz
        exact (mem_insert.mp (hw (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
      have e := sum_erase_add _ (fun z : ℕ => z) a
      have l := bound _ sub k lk
      have split : (∑ z ∈ w, z)*k = (∑ z ∈ w.erase x, z)*k + x*k := by
        rw [← e, Nat.add_mul]
      rw [split, Nat.mul_succ]
      omega
    have cu := (card_le_card hu).trans size.le
    have cv := (card_le_card hv).trans size.le
    have pu := card_pos.mpr nu
    have pv := card_pos.mpr nv
    by_cases a : x ∈ u
    · have su := side hu a pv cv
      have b : x ∈ v := by
        by_contra b
        have z := bound v (old hv b) _ cu
        have := Nat.le_mul_of_pos_right x pv
        omega
      have sv := side hv b pu cu
      have c : u.card = v.card := by
        rcases lt_trichotomy u.card v.card with f|f|f
        · have bound' : x*(u.card+1) ≤ x*v.card := Nat.mul_le_mul_left x f
          omega
        · exact f
        · have bound' : x*(v.card+1) ≤ x*u.card := Nat.mul_le_mul_left x f
          omega
      rw [c] at eq
      have e := Nat.eq_of_mul_eq_mul_right pv eq
      have sub {w : Finset ℕ} (hw : w ⊆ insert x s) : w.erase x ⊆ s := by
        intro z hz
        exact (mem_insert.mp (hw (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
      have cc : (u.erase x).card = (v.erase x).card := by
        rw [card_erase_of_mem a,card_erase_of_mem b,c]
      have e' : (∑ z ∈ u.erase x, z) = ∑ z ∈ v.erase x, z := by
        have au := sum_erase_add _ (fun z : ℕ => z) a
        have bv := sum_erase_add _ (fun z : ℕ => z) b
        omega
      have same : u.erase x = v.erase x := by
        by_cases h : 0 < (u.erase x).card
        · exact good _ _ (sub hu) (sub hv) (card_pos.mp h) (card_pos.mp (cc ▸ h))
            (by rw [cc,e'])
        · rw [card_eq_zero.mp (show (u.erase x).card = 0 by omega),
              card_eq_zero.mp (show (v.erase x).card = 0 by omega)]
      simpa [insert_erase a,insert_erase b] using congrArg (insert x) same
    · have b : x ∉ v := by
        intro b
        have sv := side hv b pu cu
        have z := bound u (old hu a) _ cv
        have := Nat.le_mul_of_pos_right x pu
        omega
      exact good _ _ (old hu a) (old hv b) nu nv eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/oeis-a259544.R1.H1.R1.H2.R1.lean#L195-L223 (via LTS Wiki)
private theorem shift_down {s : Finset ℕ} {b : ℕ} (hb : ∀ z ∈ s, b ≤ z)
    (good : hasDistinctMeans s) : hasDistinctMeans (s.image fun z => z-b) := by
  let f := fun z : ℕ => z-b
  have inj {w : Finset ℕ} (ws : w ⊆ s) : Set.InjOn f (w:Set ℕ) := by
    intro i hi j hj eq
    have := hb i (ws hi)
    have := hb j (ws hj)
    dsimp only [f] at eq
    omega
  have sumid {w : Finset ℕ} (ws : w ⊆ s) :
      (∑ z ∈ w.image f,z)+w.card*b=∑ z ∈ w,z := by
    rw [sum_image (fun _ hi _ hj => inj ws hi hj)]
    calc (∑ z ∈ w,f z)+w.card*b = ∑ z ∈ w,(f z+b) := by simp [sum_add_distrib]
         _ = _ := sum_congr rfl fun z hz => Nat.sub_add_cancel (hb _ (ws hz))
  intro u v hu hv pu pv eq
  obtain ⟨l,ls,leq⟩ := subset_image_iff.mp hu
  obtain ⟨r,rs,req⟩ := subset_image_iff.mp hv
  change l.image f=u at leq
  change r.image f=v at req
  subst u
  subst v
  have lc := card_image_of_injOn (inj ls)
  have rc := card_image_of_injOn (inj rs)
  rw [lc,rc] at eq
  have equal : (∑ z ∈ l,z)*r.card=(∑ z ∈ r,z)*l.card := by
    rw [←sumid ls,←sumid rs]
    nlinarith only [eq]
  have lr := good l r ls rs (by simpa using pu) (by simpa using pv) equal
  rw [lr]

/-- A disjoint relation of equal or consecutive lengths cannot survive zero. -/
lemma gap {s u v : Finset ℕ} (h : hasDistinctMeans (insert 0 s)) (p : 0 ∉ s)
    (hu : u ⊆ s) (hv : v ⊆ s) (d : Disjoint u v) (nu : u.Nonempty)
    (nv : v.Nonempty) (he : (∑ z ∈ u, z) = ∑ z ∈ v, z)
    (hl : u.card ≤ v.card) : u.card+2 ≤ v.card := by
  have us := hu.trans (subset_insert 0 s)
  have vs := hv.trans (subset_insert 0 s)
  have zu : 0 ∉ u := fun e => p (hu e)
  have zv : 0 ∉ v := fun e => p (hv e)
  have ne : u.card ≠ v.card := by
    intro e
    have eq := h u v us vs nu nv (by rw [he,e])
    obtain ⟨z,hz⟩ := nu
    exact disjoint_left.mp d hz (eq ▸ hz)
  have step : u.card + 1 ≠ v.card := by
    intro e
    have eq := h (insert 0 u) v (insert_subset_insert 0 hu) vs
      (insert_nonempty _ _) nv (by rw [sum_insert zu,card_insert_of_notMem zu,zero_add,he,e])
    exact zv (eq ▸ mem_insert_self _ _)
  omega

lemma exclude (h₁ : H1) (h₂ : H2) (s : Finset ℕ)
    (size : 4 ≤ s.card) (bd : ∀ z ∈ s, 0 < z ∧ z+1 < 2^s.card)
    (good : hasDistinctMeans (insert 0 s)) : False := by
  have z : 0 ∉ s := fun a => (Nat.lt_irrefl 0) (bd 0 a).1
  have base : hasDistinctMeans s := fun u v hu hv =>
    good u v (hu.trans (subset_insert _ _)) (hv.trans (subset_insert _ _))
  have bad : ∃ u v : Finset ℕ, u ⊆ s ∧ v ⊆ s ∧ u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      ((∑ x ∈ u, x)*v.card = (∑ x ∈ v, x)*(u.card+1) ∨
       (∑ x ∈ u, x)*(v.card+1) = (∑ x ∈ v, x)*(u.card+1)) := by
    by_cases c : ∃ a b : Finset ℕ, a ⊆ s ∧ b ⊆ s ∧ Disjoint a b ∧ a.Nonempty ∧
        b.Nonempty ∧ (∑ x ∈ a, x) = (∑ x ∈ b, x)
    · have adj : ∀ a b : Finset ℕ, a ⊆ s → b ⊆ s → Disjoint a b → a.Nonempty → b.Nonempty →
          (∑ z ∈ a, z) = (∑ z ∈ b, z) → a.card+1 ≠ b.card := by
        intro a b ha hb d na nb e hsuc
        have := gap good z ha hb d na nb e (by omega)
        omega
      apply h₂ s size bd base adj
      obtain ⟨a,b,ha,hb,d,na,nb,e⟩ := c
      rcases le_total a.card b.card with l|l
      · exact ⟨a,b,ha,hb,d,na,nb,e,gap good z ha hb d na nb e l⟩
      · exact ⟨b,a,hb,ha,d.symm,nb,na,e.symm,gap good z hb ha d.symm nb na e.symm l⟩
    · exact h₁ s size bd base (fun a b ha hb d na nb e => c ⟨a,b,ha,hb,d,na,nb,e⟩)
  obtain ⟨u,v,hu,hv,_,nv,ne,e⟩ := bad
  have zu : 0 ∉ u := fun t => z (hu t)
  have zv : 0 ∉ v := fun t => z (hv t)
  rcases e with e|e
  · have eq := good (insert 0 u) v (insert_subset_insert 0 hu) (hv.trans (subset_insert _ _))
      (insert_nonempty _ _) nv (by rw [sum_insert zu,card_insert_of_notMem zu,zero_add]; exact e)
    exact zv (eq ▸ mem_insert_self _ _)
  · have eq := good (insert 0 u) (insert 0 v) (insert_subset_insert 0 hu)
      (insert_subset_insert 0 hv) (insert_nonempty _ _) (insert_nonempty _ _) (by
        rw [sum_insert zu,card_insert_of_notMem zu,sum_insert zv,card_insert_of_notMem zv]
        simpa using e)
    exact ne (by simpa [zu,zv] using congrArg (fun t : Finset ℕ => t.erase 0) eq)

lemma tiny (n : ℕ) (hn : 0 < n) (lt : n < 4) (s : Finset ℕ) (c : s.card = n)
    (bd : ∀ x ∈ s, 0 < x ∧ x < 2^(n-1)) (good : hasDistinctMeans s) : False := by
  have sub : s ⊆ Icc 1 (2^(n-1)-1) := by
    intro x hx
    have := bd x hx
    exact mem_Icc.mpr (by omega)
  have l := card_le_card sub
  rw [Nat.card_Icc,c] at l
  interval_cases n
  · exact (by decide : ¬ (1 : ℕ) ≤ 2^(1-1)-1+1-1) l
  · exact (by decide : ¬ (2 : ℕ) ≤ 2^(2-1)-1+1-1) l
  · have eq : s = Icc 1 (3 : ℕ) := eq_of_subset_of_card_le sub (by rw [Nat.card_Icc,c])
    rw [eq] at good
    exact (show ({2} : Finset ℕ) ≠ {1,3} by decide)
      (good {2} {1,3} (by decide) (by decide) (by decide) (by decide) (by decide))

theorem main : H1 → H2 → OMA.R_oeis_a259544_R2.H1 := by
  intro h₁ h₂ n hn
  constructor
  · intro lt
    by_contra ne
    obtain ⟨w,wc,wp,wg⟩ := grow n
    have ex : {m : ℕ | ∃ s : Finset ℕ, s.card = n ∧
        (∀ x ∈ s, 0 < x ∧ x ≤ m) ∧ hasDistinctMeans s}.Nonempty := by
      exact ⟨∑ z ∈ w, z,w,wc,fun x hx => ⟨wp x hx,
        single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hx⟩,wg⟩
    obtain ⟨s,c,bd,g⟩ := Nat.sInf_mem ex
    have b : ∀ z ∈ s, 0 < z ∧ z < 2^(n-1) :=
      fun z hz => ⟨(bd z hz).1,lt_of_le_of_lt (bd z hz).2 lt⟩
    by_cases small : n < 4
    · exact tiny n hn small s c b g
    have sn : s.Nonempty := card_pos.mp (by omega)
    let p := s.min' sn
    have mem : p ∈ s := min'_mem _ _
    have lower : ∀ z ∈ s, p ≤ z := fun _ hz => min'_le _ _ hz
    let t := s.image fun z => z-p
    have tc : t.card = n := by
      refine (card_image_of_injOn ?_).trans c
      intro i hi j hj eq
      have := lower i hi
      have := lower j hj
      dsimp at eq
      omega
    have zt : 0 ∈ t := mem_image.mpr ⟨p,mem,Nat.sub_self _⟩
    have ec : (t.erase 0).card = n-1 := by rw [card_erase_of_mem zt,tc]
    apply exclude h₁ h₂ (t.erase 0) (by omega)
    · intro y hy
      rw [ec]
      obtain ⟨nz,m⟩ := mem_erase.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      have := (b p mem).1
      have := (b x hx).2
      omega
    · rw [insert_erase zt]
      exact shift_down lower g
  · rintro rfl
    rw [OMA.R_oeis_a259544_R2.a_four]
    decide

end OMA.R_oeis_a259544_R2_H1_R2
