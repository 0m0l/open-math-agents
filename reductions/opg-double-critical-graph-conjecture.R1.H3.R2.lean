import OMAReductions.R_opg_double_critical_graph_conjecture_R1

/-!
# Neighbors of a vertex of degree one above the chromatic number

After deleting an edge, every ordered pair of distinct colors occurs on
a three-edge path between its ends. For a vertex of degree k+3 in a graph
of chromatic number k+2, this forces a strict degree increase towards
each neighbor missing another neighbor. The proof counts three distinct
colors that must recur outside the closed neighborhood.
-/

namespace OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2

open SimpleGraph Finset OMA.S_opg_double_critical_graph_conjecture
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k : ℕ} {x y z : V}

private def Good (G : SimpleGraph V) (x y : V) (f : V → Fin k) : Prop :=
  ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → f a ≠ f b

private lemma paint (dc : IsDoubleCritical G) (hk : 0 < k)
    (chi : G.chromaticNumber = ↑(k + 2)) (e : G.Adj x y) :
    ∃ f : V → Fin k, Good G x y f := by
  let T := ({x,y} : Set V)ᶜ
  have h : (G.induce T).chromaticNumber ≤ ↑k := by
    apply (ENat.add_le_add_iff_right (by norm_num : (2 : ℕ∞) ≠ ⊤)).mp
    rw [dc.2 x y e, chi]
    simp
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp h
  let f (v : V) := if hv : v ∈ T then c ⟨v,hv⟩ else (⟨0,hk⟩ : Fin k)
  refine ⟨f, ?_⟩
  intro a b ax ay bx by' ab
  have ha : a ∈ T := by simp [T, ax, ay]
  have hb : b ∈ T := by simp [T, bx, by']
  simpa only [f, dif_pos ha, dif_pos hb] using
    c.valid (show (G.induce T).Adj ⟨a,ha⟩ ⟨b,hb⟩ from ab)

/-- A recoloring that saves a color must leave a conflict on the new class. -/
private lemma conflict (chi : G.chromaticNumber = ↑(k + 2))
    (J : V → Prop) (g : V → Fin k)
    (ok : ∀ a b, ¬ J a → ¬ J b → G.Adj a b → g a ≠ g b) :
    ∃ a b, J a ∧ J b ∧ G.Adj a b := by
  by_contra bad
  let c (a : V) : Option (Fin k) := if J a then none else some (g a)
  have valid {a b : V} (e : G.Adj a b) : c a ≠ c b := by
    by_cases ha : J a <;> by_cases hb : J b
    · exact (bad ⟨a,b,ha,hb,e⟩).elim
    · simp [c,ha,hb]
    · simp [c,ha,hb]
    · simp [c,ha,hb,ok a b ha hb e]
  have h := (Coloring.mk c valid).colorable.chromaticNumber_le
  rw [chi, ENat.natCast_le_natCast, Fintype.card_option, Fintype.card_fin] at h
  omega

private lemma common (chi : G.chromaticNumber = ↑(k + 2))
    (e : G.Adj x y) {f : V → Fin k} (hf : Good G x y f) (i : Fin k) :
    ∃ a, G.Adj x a ∧ G.Adj y a ∧ f a = i := by
  let J (a : V) := a = y ∨ (G.Adj x a ∧ f a = i)
  let g (a : V) := if a = x then i else f a
  have ok (a b : V) (ha : ¬ J a) (hb : ¬ J b) (ab : G.Adj a b) : g a ≠ g b := by
    have ay : a ≠ y := fun h => ha (.inl h)
    have by' : b ≠ y := fun h => hb (.inl h)
    by_cases ax : a = x
    · subst a
      simp only [g, if_pos rfl, if_neg ab.ne']
      exact fun h => hb (.inr ⟨ab,h.symm⟩)
    by_cases bx : b = x
    · subst b
      simp only [g, if_pos rfl, if_neg ax]
      exact fun h => ha (.inr ⟨ab.symm,h⟩)
    simpa only [g, if_neg ax, if_neg bx] using hf a b ax ay bx by' ab
  obtain ⟨a,b,ha,hb,ab⟩ := conflict chi J g ok
  rcases ha with rfl | ⟨xa,ai⟩ <;> rcases hb with rfl | ⟨xb,bi⟩
  · exact (ab.ne rfl).elim
  · exact ⟨b,xb,ab,bi⟩
  · exact ⟨a,xa,ab.symm,ai⟩
  · by_cases ay : a = y
    · exact ⟨b,xb,ay ▸ ab,bi⟩
    by_cases by' : b = y
    · exact ⟨a,xa,by' ▸ ab.symm,ai⟩
    exact (hf a b xa.ne' ay xb.ne' by' ab (ai.trans bi.symm)).elim

private lemma pair (chi : G.chromaticNumber = ↑(k + 2))
    (e : G.Adj x y) {f : V → Fin k} (hf : Good G x y f) {i j : Fin k} (ij : i ≠ j) :
    ∃ a b, G.Adj x a ∧ a ≠ y ∧ f a = i ∧ G.Adj y b ∧ b ≠ x ∧ f b = j ∧ G.Adj a b := by
  let A (a : V) := G.Adj x a ∧ a ≠ y ∧ f a = i
  let B (a : V) := G.Adj y a ∧ a ≠ x ∧ f a = j
  let J (a : V) := A a ∨ B a
  let g (a : V) := if a = x then i else if a = y then j else f a
  have left (b : V) (hb : ¬ J b) (xb : G.Adj x b) : g x ≠ g b := by
    by_cases by' : b = y
    · subst b
      simp [g,e.ne',ij]
    simp only [g, if_pos rfl, if_neg xb.ne', if_neg by']
    exact fun h => hb (.inl ⟨xb,by',h.symm⟩)
  have right (b : V) (hb : ¬ J b) (yb : G.Adj y b) : g y ≠ g b := by
    by_cases bx : b = x
    · subst b
      simp [g,e.ne',ij.symm]
    simp only [g, if_neg e.ne', if_neg bx, if_neg yb.ne']
    exact fun h => hb (.inr ⟨yb,bx,h.symm⟩)
  have ok (a b : V) (ha : ¬ J a) (hb : ¬ J b) (ab : G.Adj a b) : g a ≠ g b := by
    by_cases ax : a = x
    · subst a; exact left b hb ab
    by_cases ay : a = y
    · subst a; exact right b hb ab
    by_cases bx : b = x
    · subst b; exact (left a ha ab.symm).symm
    by_cases by' : b = y
    · subst b; exact (right a ha ab.symm).symm
    simpa only [g, if_neg ax, if_neg ay, if_neg bx, if_neg by'] using hf a b ax ay bx by' ab
  obtain ⟨a,b,ha,hb,ab⟩ := conflict chi J g ok
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hf a b ha.1.ne' ha.2.1 hb.1.ne' hb.2.1 ab (ha.2.2.trans hb.2.2.symm)).elim
  · exact ⟨a,b,ha.1,ha.2.1,ha.2.2,hb.1,hb.2.1,hb.2.2,ab⟩
  · exact ⟨b,a,hb.1,hb.2.1,hb.2.2,ha.1,ha.2.1,ha.2.2,ab.symm⟩
  · exact (hf a b ha.2.1 ha.1.ne' hb.2.1 hb.1.ne' ab (ha.2.2.trans hb.2.2.symm)).elim

variable [Fintype V]

private noncomputable def N (G : SimpleGraph V) (x : V) := univ.filter (G.Adj x)
private noncomputable def T (G : SimpleGraph V) (x y : V) := (N G x).filter (G.Adj y)
private noncomputable def D (G : SimpleGraph V) (x y : V) :=
  ((N G x).erase y).filter (fun z => ¬ G.Adj y z)

@[simp] private lemma mn {v : V} : v ∈ N G x ↔ G.Adj x v := by simp [N]
@[simp] private lemma mt' {v : V} : v ∈ T G x y ↔ G.Adj x v ∧ G.Adj y v := by simp [T]
@[simp] private lemma md {v : V} :
    v ∈ D G x y ↔ v ≠ y ∧ G.Adj x v ∧ ¬ G.Adj y v := by simp [D, and_assoc]

private lemma split_count (e : G.Adj x y) :
    (T G x y).card + (D G x y).card + 1 = (N G x).card := by
  have h : ((N G x).erase y).filter (G.Adj y) = T G x y := by
    ext v
    simp only [mem_filter, mem_erase, mn, mt']
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne',h.1⟩,h.2⟩⟩
  rw [← h, D, card_filter_add_card_filter_not, card_erase_add_one (mn.mpr e)]

private structure Data (G : SimpleGraph V) (k : ℕ) : Prop where
  dc : IsDoubleCritical G
  chi : G.chromaticNumber = ↑(k + 2)
  pos : 0 < k
  nt : G ≠ ⊤

private lemma all_colors (chi : G.chromaticNumber = ↑(k + 2)) (e : G.Adj x y)
    {f : V → Fin k} (hf : Good G x y f) : ((T G x y).image f).card = k := by
  have h : (T G x y).image f = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨a,xa,ya,ai⟩ := common chi e hf i
    exact mem_image.mpr ⟨a,mt'.mpr ⟨xa,ya⟩,ai⟩
  simp [h]

private lemma many (d : Data G k) (e : G.Adj x y) : k ≤ (T G x y).card := by
  obtain ⟨f,hf⟩ := paint d.dc d.pos d.chi e
  exact (all_colors d.chi e hf).symm.le.trans card_image_le

/-- A clique of size k+1 leaves no room for an edge outside it. An edge
entering it from outside then needs k distinct common neighbors inside it,
forcing the outside endpoint to see the entire clique. -/
private lemma no_large (d : Data G k) (S : Finset V)
    (cl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) (big : k+1 ≤ S.card) : False := by
  have independent {a b} (ha : a ∉ S) (hb : b ∉ S) (e : G.Adj a b) : False := by
    obtain ⟨f,hf⟩ := paint d.dc d.pos d.chi e
    have h : S.card ≤ (univ : Finset (Fin k)).card := by
      apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
      intro u hu v hv eq
      by_contra uv
      exact hf u v (by rintro rfl; exact ha hu) (by rintro rfl; exact hb hu)
        (by rintro rfl; exact ha hv) (by rintro rfl; exact hb hv) (cl u hu v hv uv) eq
    simp at h
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have full {a} (ha : a ∉ S) : ∀ b ∈ S, G.Adj a b := by
    have av : a ≠ v := by rintro rfl; exact ha hv
    obtain ⟨p⟩ := d.dc.1.preconnected a v
    have e := p.adj_snd (Walk.not_nil_of_ne av)
    have hs : p.snd ∈ S := by by_contra h; exact independent ha h e
    have sub : insert p.snd (T G a p.snd) ⊆ S := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact hs
      · by_contra h
        exact independent ha h (mt'.mp hb).1
    have all : ∀ b ∈ S, G.Adj a b := by
      intro b hb
      by_contra no
      have apart : b ≠ p.snd := by rintro rfl; exact no e
      obtain ⟨f,hf⟩ := paint d.dc d.pos d.chi e
      have bound : (S.erase p.snd).card ≤ (univ : Finset (Fin k)).card := by
        apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
        intro u hu w hw eq
        obtain ⟨us,hu'⟩ := mem_erase.mp hu
        obtain ⟨ws,hw'⟩ := mem_erase.mp hw
        by_contra uw
        exact hf u w (by rintro rfl; exact ha hu') us (by rintro rfl; exact ha hw') ws
          (cl u hu' w hw' uw) eq
      simp only [card_univ,Fintype.card_fin] at bound
      have incl : insert b (T G a p.snd) ⊆ S.erase p.snd := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_erase.mpr ⟨apart,hb⟩
        · exact mem_erase.mpr ⟨(mt'.mp hw).2.ne',sub (mem_insert_of_mem hw)⟩
      have h := (card_le_card incl).trans bound
      rw [card_insert_of_notMem (by simp [no])] at h
      have := many d e
      omega
    exact all
  apply d.nt
  apply top_unique
  intro a b ne
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact cl a ha b hb ne
    · exact (full hb a ha).symm
  by_cases hb : b ∈ S
  · exact full ha b hb
  obtain ⟨f,hf⟩ := paint d.dc d.pos d.chi (full ha v hv)
  have hcol := common d.chi (full ha v hv) hf (f b)
  obtain ⟨u,au,vu,eq⟩ := hcol
  have hu : u ∈ S := by by_contra hn; exact independent ha hn au
  exact (hf u b au.ne' vu.ne' (show b ≠ a from (show a ≠ b from ne).symm)
    (by rintro rfl; exact hb hv) (full hb u hu).symm eq).elim

private lemma missing (d : Data G k) (x : V) {B : Finset V} (sub : B ⊆ N G x)
    (big : k ≤ B.card) : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ¬ G.Adj a b := by
  by_contra! h
  apply no_large d (insert x B)
  · intro a ha b hb ne
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact (ne rfl).elim
    · exact mn.mp (sub hb')
    · exact (mn.mp (sub ha')).symm
    · exact h a ha' b hb' ne
  · rw [card_insert_of_notMem (fun hx => (mn.mp (sub hx)).ne rfl)]
    omega

private lemma extend_gap (d : Data G k) (e : G.Adj x y) (hz : z ∈ D G x y) :
    ∃ w ∈ D G x z, G.Adj y w := by
  obtain ⟨f,hf⟩ := paint d.dc d.pos d.chi e
  obtain ⟨w,xw,yw,eq⟩ := common d.chi e hf (f z)
  obtain ⟨zy,xz,nyz⟩ := md.mp hz
  exact ⟨w,md.mpr ⟨by rintro rfl; exact nyz yw,xw,
    fun h => hf w z xw.ne' yw.ne' xz.ne' zy h.symm eq⟩,yw⟩

private lemma second_gap (d : Data G k) (e : G.Adj x y) (hz : z ∈ D G x y) :
    ∃ t ∈ D G x y, G.Adj z t := by
  obtain ⟨zy,xz,no⟩ := md.mp hz
  exact extend_gap d xz (md.mpr ⟨zy.symm,e,fun h => no h.symm⟩)

private lemma lower (d : Data G k) (x : V) : k + 3 ≤ (N G x).card := by
  obtain ⟨a,xa⟩ : ∃ a, G.Adj x a := by
    by_contra! no
    apply d.nt
    apply top_unique
    intro u v ne
    have eq (w : V) : x = w := by
      obtain ⟨p⟩ := d.dc.1.preconnected x w
      by_contra h
      exact no _ (p.adj_snd (Walk.not_nil_of_ne h))
    exact ((show u ≠ v from ne) ((eq u).symm.trans (eq v))).elim
  have h := many d xa
  have h' := split_count xa
  obtain ⟨y,hy,z,hz,yz,no⟩ := missing d x (Subset.rfl : N G x ⊆ N G x) (by omega)
  have xy := mn.mp hy
  have zD : z ∈ D G x y := md.mpr ⟨yz.symm,mn.mp hz,no⟩
  obtain ⟨t,ht,zt⟩ := second_gap d xy zD
  have bound := card_le_card (show ({z,t} : Finset V) ⊆ D G x y by
    exact insert_subset zD (singleton_subset_iff.mpr ht))
  rw [card_pair zt.ne] at bound
  have := many d xy
  have := split_count xy
  omega

private lemma exact_two (d : Data G k) (tight : (N G x).card = k+3)
    (xy : G.Adj x y) {t : V} (hz : z ∈ D G x y) (ht : t ∈ D G x y) (ne : z ≠ t) :
    D G x y = {z,t} ∧ (T G x y).card = k := by
  have s := split_count xy
  have m := many d xy
  have eq : ({z,t} : Finset V) = D G x y :=
    eq_of_subset_of_card_le (insert_subset hz (singleton_subset_iff.mpr ht))
      (by rw [card_pair ne]; omega)
  rw [← eq, card_pair ne] at s
  exact ⟨eq.symm,by omega⟩

/-- Each of the two missed neighbors has just one mate in the common
neighborhood. The mate carries the same color. -/
private lemma mate (d : Data G k) (tight : (N G x).card = k+3)
    (xy : G.Adj x y) {f : V → Fin k} (hf : Good G x y f) (hz : z ∈ D G x y) :
    ∃ a ∈ T G x y, f a = f z ∧ D G x z = {y,a} := by
  obtain ⟨a,xa,ya,eq⟩ := common d.chi xy hf (f z)
  obtain ⟨zy,xz,no⟩ := md.mp hz
  have hy : y ∈ D G x z := md.mpr ⟨zy.symm,xy,fun h => no h.symm⟩
  have ha : a ∈ D G x z := md.mpr ⟨by rintro rfl; exact no ya,xa,
    fun h => hf a z xa.ne' ya.ne' xz.ne' zy h.symm eq⟩
  exact ⟨a,mt'.mpr ⟨xa,ya⟩,eq,(exact_two d tight xz hy ha ya.ne).1⟩

/-- A missing edge between common neighbors, the first with a unique
color on the x side, forces the second color to reappear on the y side. -/
private lemma external (d : Data G k) (xy : G.Adj x y) {f : V → Fin k}
    (hf : Good G x y f) (inj : Set.InjOn f (T G x y : Set V))
    {u v : V} (hu : u ∈ T G x y) (hv : v ∈ T G x y) (ne : u ≠ v) (no : ¬ G.Adj u v)
    (single : ∀ a, G.Adj x a → a ≠ y → f a = f u → a = u) :
    f v ∈ (D G y x).image f := by
  obtain ⟨a,b,xa,ay,eq,yb,bx,be,ab⟩ := pair d.chi xy hf (fun he => ne (inj hu hv he))
  have au := single a xa ay eq
  refine mem_image.mpr ⟨b,md.mpr ⟨bx,yb,?_⟩,be⟩
  intro xb
  have bv := inj (mt'.mpr ⟨xb,yb⟩) hv be
  exact no (au ▸ bv ▸ ab)

private noncomputable def active (G : SimpleGraph V) (x : V) :=
  (N G x).filter fun y => (D G x y).Nonempty

private lemma ends (xy : G.Adj x y) (hz : z ∈ D G x y) :
    y ∈ active G x ∧ z ∈ active G x := by
  obtain ⟨zy,xz,no⟩ := md.mp hz
  exact ⟨mem_filter.mpr ⟨mn.mpr xy,z,hz⟩,
    mem_filter.mpr ⟨mn.mpr xz,y,md.mpr ⟨zy.symm,xy,fun e => no e.symm⟩⟩⟩

/-- Remove y and the two mates. The remaining set cannot be a clique.
The ends u,v of a missing edge in it have singleton colors on the x side.
A second missing edge at u then forces a third repeated color on the y side. -/
private lemma increase (d : Data G k) (tight : (N G x).card = k+3)
    (xy : G.Adj x y) (hz : z ∈ D G x y) :
    k+4 ≤ (N G y).card ∧ 7 ≤ (active G x).card := by
  obtain ⟨t,ht,zt⟩ := second_gap d xy hz
  obtain ⟨cover,size⟩ := exact_two d tight xy hz ht zt.ne
  obtain ⟨f,hf⟩ := paint d.dc d.pos d.chi xy
  have inj : Set.InjOn f (T G x y : Set V) :=
    injOn_of_card_image_eq ((all_colors d.chi xy hf).trans size.symm)
  obtain ⟨a,ha,az,dz⟩ := mate d tight xy hf hz
  obtain ⟨b,hb,bt,dt⟩ := mate d tight xy hf ht
  let B := (((N G x).erase y).erase a).erase b
  have sub : B ⊆ N G x := fun _ h =>
    mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h))
  have big : k ≤ B.card := by
    unfold B
    simp only [card_erase_eq_ite]
    split_ifs <;> omega
  have loc {u v : V} (hu : u ∈ B) (hv : v ∈ B) (ne : u ≠ v) (no : ¬ G.Adj u v) :
      u ∈ T G x y ∧ ∀ r, G.Adj x r → r ≠ y → f r = f u → r = u := by
    have xu := mn.mp (sub hu)
    simp only [B,mem_erase] at hu hv
    have yu : G.Adj y u := by
      by_contra yn
      have um := md.mpr (show u ≠ y ∧ G.Adj x u ∧ ¬ G.Adj y u from ⟨hu.2.2.1,xu,yn⟩)
      have vm : v ∈ D G x u := md.mpr ⟨ne.symm,mn.mp hv.2.2.2,no⟩
      rw [cover,mem_insert,mem_singleton] at um
      rcases um with rfl | rfl
      · rw [dz,mem_insert,mem_singleton] at vm
        exact vm.elim hv.2.2.1 hv.2.1
      · rw [dt,mem_insert,mem_singleton] at vm
        exact vm.elim hv.2.2.1 hv.1
    have ut : u ∈ T G x y := mt'.mpr ⟨xu,yu⟩
    refine ⟨ut,?_⟩
    intro r xr ry eq
    by_cases yr : G.Adj y r
    · exact inj (mt'.mpr ⟨xr,yr⟩) ut eq
    have rm : r ∈ D G x y := md.mpr ⟨ry,xr,yr⟩
    rw [cover,mem_insert,mem_singleton] at rm
    rcases rm with rfl | rfl
    · exact (hu.2.1 (inj ut ha (eq.symm.trans az.symm))).elim
    · exact (hu.1 (inj ut hb (eq.symm.trans bt.symm))).elim
  obtain ⟨u,hu,v,hv,uv,no⟩ := missing d x sub big
  obtain ⟨ut,su⟩ := loc hu hv uv no
  obtain ⟨vt,sv⟩ := loc hv hu uv.symm (fun h => no h.symm)
  obtain ⟨xu,yu⟩ := mt'.mp ut
  obtain ⟨w,hw,vw⟩ := second_gap d xu (md.mpr ⟨uv.symm,(mt'.mp vt).1,no⟩)
  obtain ⟨wu,xw,uw⟩ := md.mp hw
  have wt : w ∈ T G x y := by
    refine mt'.mpr ⟨xw,?_⟩
    by_contra yn
    have wm : w ∈ D G x y := md.mpr ⟨by rintro rfl; exact uw yu.symm,xw,yn⟩
    rw [cover,mem_insert,mem_singleton] at wm
    have um : u ∈ D G x w := md.mpr ⟨wu.symm,xu,fun e => uw e.symm⟩
    simp only [B,mem_erase] at hu
    rcases wm with rfl | rfl
    · rw [dz,mem_insert,mem_singleton] at um
      exact um.elim hu.2.2.1 hu.2.1
    · rw [dt,mem_insert,mem_singleton] at um
      exact um.elim hu.2.2.1 hu.1
  have incl : ({f u,f v,f w} : Finset (Fin k)) ⊆ (D G y x).image f := by
    refine insert_subset (external d xy hf inj vt ut uv.symm (fun e => no e.symm) sv) ?_
    exact insert_subset (external d xy hf inj ut vt uv no su)
      (singleton_subset_iff.mpr (external d xy hf inj ut wt wu.symm uw su))
  have lo := (card_le_card incl).trans card_image_le
  have uv' : f u ≠ f v := fun h => uv (inj ut vt h)
  have uw' : f u ≠ f w := fun h => wu (inj ut wt h).symm
  have vw' : f v ≠ f w := fun h => vw.ne (inj vt wt h)
  simp [uv',uw',vw'] at lo
  constructor
  · have := split_count xy.symm
    have := many d xy.symm
    omega
  -- The four common neighbors a,b,u,v are distinct and active.
  have ab : a ≠ b := by
    intro eq
    exact hf z t (md.mp hz).2.1.ne' (md.mp hz).1 (md.mp ht).2.1.ne' (md.mp ht).1
      zt (az.symm.trans ((congrArg f eq).trans bt))
  have aa := (ends (md.mp hz).2.1 (show a ∈ D G x z by rw [dz]; simp)).2
  have ba := (ends (md.mp ht).2.1 (show b ∈ D G x t by rw [dt]; simp)).2
  obtain ⟨ua,va⟩ := ends xu (md.mpr ⟨uv.symm,(mt'.mp vt).1,no⟩)
  let Q : Finset V := {u,v,a,b}
  have qc : Q.card = 4 := by
    simp only [B,mem_erase] at hu hv
    simp [Q,uv,hu.1,hu.2.1,hv.1,hv.2.1,ab]
  have qs : Q ⊆ T G x y ∩ active G x := by
    simp only [Q,insert_subset_iff,singleton_subset_iff,mem_inter]
    exact ⟨⟨ut,ua⟩,⟨vt,va⟩,⟨ha,aa⟩,hb,ba⟩
  have subQ : insert y (insert z (insert t Q)) ⊆ active G x :=
    insert_subset (ends xy hz).1 (insert_subset (ends xy hz).2
      (insert_subset (ends xy ht).2 (qs.trans inter_subset_right)))
  have out {r : V} (hr : ¬ G.Adj y r) : r ∉ Q :=
    fun h => hr (mt'.mp (mem_inter.mp (qs h)).1).2
  have cnt := card_le_card subQ
  rw [card_insert_of_notMem (by simp [(md.mp hz).1.symm,(md.mp ht).1.symm,
        out (show ¬ G.Adj y y from fun e => e.ne rfl)]),
    card_insert_of_notMem (by simp [zt.ne,out (md.mp hz).2.2]),
    card_insert_of_notMem (out (md.mp ht).2.2),qc] at cnt
  exact cnt

private lemma seven (d : Data G k) (tight : (N G x).card = k+3) :
    7 ≤ ((N G x).filter fun y => k+4 ≤ (N G y).card).card := by
  obtain ⟨y,hy,z,hz,yz,no⟩ := missing d x (Subset.rfl : N G x ⊆ N G x) (by omega)
  have bound := (increase d tight (mn.mp hy) (md.mpr ⟨yz.symm,mn.mp hz,no⟩)).2
  apply bound.trans
  apply card_le_card
  intro u hu
  obtain ⟨xu,v,hv⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨xu,(increase d tight (mn.mp xu) hv).1⟩

/-- A vertex of degree one above the chromatic number has at least seven
higher-degree neighbors. Every neighbor missing any other neighbor has
higher degree and misses exactly two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 4 ≤ k →
    IsDoubleCritical G → G.chromaticNumber = ↑(k+2) →
    (∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ k) →
    (∀ x, k+3 ≤ (univ.filter (G.Adj x)).card) →
    (∃ x, (univ.filter (G.Adj x)).card = k+3) →
    (∀ x, (univ.filter (G.Adj x)).card = k+3 →
      7 ≤ ((univ.filter (G.Adj x)).filter fun y => k+4 ≤ (univ.filter (G.Adj y)).card).card ∧
      ∀ y, G.Adj x y →
        let M := ((univ.filter (G.Adj x)).erase y).filter fun z => ¬ G.Adj y z
        M.Nonempty → M.card = 2 ∧ k+4 ≤ (univ.filter (G.Adj y)).card) → False

/-- At higher minimum degree every nonempty set of missed neighbors
contains an edge, and each edge has at least k common neighbors. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 4 ≤ k →
    IsDoubleCritical G → G.chromaticNumber = ↑(k+2) →
    (∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ k) →
    (∀ x, k+4 ≤ (univ.filter (G.Adj x)).card) →
    (∀ x y, G.Adj x y → k ≤ ((univ.filter (G.Adj x)).filter (G.Adj y)).card ∧
      ∀ z, z ≠ y → G.Adj x z → ¬ G.Adj y z →
        ∃ t, t ≠ y ∧ G.Adj x t ∧ ¬ G.Adj y t ∧ G.Adj z t) → False

theorem main : H1 → H2 → OMA.R_opg_double_critical_graph_conjecture_R1.H3 := by
  intro h1 h2 W _ F dc ge
  by_contra nt
  have fin : F.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) F.colorable_of_fintype.chromaticNumber_le
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp fin
  have hn6 : 6 ≤ n := by rw [← hn] at ge; exact_mod_cast ge
  let m := n-2
  have hm : 4 ≤ m := by unfold m; omega
  have chi : F.chromaticNumber = ↑(m+2) := by rw [show m+2 = n by unfold m; omega,hn]
  have d : Data F m := ⟨dc,chi,by omega,nt⟩
  have small (S : Finset W) (h : F.IsClique (S : Set W)) : S.card ≤ m := by
    by_contra! big
    exact no_large d S (fun _ ha _ hb ne => h ha hb ne) big
  by_cases eq : ∃ x, (N F x).card = m+3
  · apply h1 W F m hm dc chi small (lower d) eq
    intro u tight
    refine ⟨seven d tight,?_⟩
    intro v uv M hM
    obtain ⟨w,hw⟩ := hM
    obtain ⟨t,ht,wt⟩ := second_gap d uv hw
    refine ⟨?_,(increase d tight uv hw).1⟩
    change (D F u v).card = 2
    rw [(exact_two d tight uv hw ht wt.ne).1,card_pair wt.ne]
  · apply h2 W F m hm dc chi small
    · intro u
      change m+4 ≤ (N F u).card
      have := lower d u
      have ne : (N F u).card ≠ m+3 := fun h => eq ⟨u,h⟩
      omega
    · intro u v uv
      refine ⟨many d uv,?_⟩
      intro w wv uw no
      obtain ⟨t,ht,wt⟩ := second_gap d uv (md.mpr ⟨wv,uw,no⟩)
      obtain ⟨tv,ut,miss⟩ := md.mp ht
      exact ⟨t,tv,ut,miss,wt⟩

end OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2
