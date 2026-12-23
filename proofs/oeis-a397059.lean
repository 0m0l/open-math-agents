import OMAStatements.S_oeis_a397059
import Mathlib

/-! Author: NOELOO6. License: Apache-2.0. -/

/-! # Free polyplets and rooted growth on the king lattice

Every rooted connected shape can be grown by adding one adjacent site at a time.
A rooted tree can be grown by single-contact additions, equivalently by reversing
leaf deletion away from the root. An orbit lists all eight square symmetries
with every possible choice of the site moved to the origin.
-/
namespace Conjectures.Polyplet
open Finset
export OMA.S_oeis_a397059 (Cell)
export OMA.S_oeis_a397059 (Shape)
export OMA.S_oeis_a397059 (Shapes)
noncomputable section
open Classical

export OMA.S_oeis_a397059 (Adj)
theorem adj_symm {u v : Cell} (h : Adj u v) : Adj v u := by
  obtain ⟨hn,h1,h2,h3,h4⟩ := h
  exact ⟨Ne.symm hn,by omega,by omega,by omega,by omega⟩
export OMA.S_oeis_a397059 (box)
theorem box_card (u : Cell) : (box u).card = 9 := by
  have h (x : ℤ) : x+1+1-(x-1)=3 := by ring
  simp [box, Int.card_Icc,h]
theorem mem_box {u v : Cell} (h : Adj u v) : v ∈ box u :=
  mem_product.mpr ⟨mem_Icc.mpr ⟨h.2.1,h.2.2.1⟩,mem_Icc.mpr h.2.2.2⟩
theorem self_box (v : Cell) : v ∈ box v := by simp [box]
export OMA.S_oeis_a397059 (fringe)
theorem fringe_bound (s : Shape) : (fringe s).card ≤ 9*s.card := calc
  _ ≤ ∑ u ∈ s, (box u).card := card_biUnion_le
  _ = _ := by simp [box_card, Nat.mul_comm]

export OMA.S_oeis_a397059 (child)

export OMA.S_oeis_a397059 (grown)

theorem mem_child {t : Bool} {s a : Shape} : a ∈ child t s ↔
    ∃ v ∉ s, (∃ u ∈ s, Adj u v) ∧
      (t = true → ∀ u ∈ s, ∀ w ∈ s, Adj u v → Adj w v → u = w) ∧ insert v s = a := by
  classical
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := mem_image.mp h
    obtain ⟨_,hn,ha,hu⟩ := mem_filter.mp hv
    exact ⟨v,hn,ha,hu,eq⟩
  · rintro ⟨v,hn,ha,hu,rfl⟩
    obtain ⟨u,hs,had⟩ := ha
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,hs,mem_box had⟩,hn,⟨u,hs,had⟩,hu⟩,rfl⟩

theorem grown_props (t : Bool) (n : ℕ) {s : Shape} (h : s ∈ grown t n) :
    s.card = n ∧ (0,0) ∈ s ∧
      (2 ≤ n → ∀ v ∈ s, ∃ u ∈ s, Adj u v) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    match n with
    | 0 => simp [grown] at h
    | 1 =>
      simp only [grown, mem_singleton] at h
      subst s
      simp
    | n+2 =>
      obtain ⟨a,ha,hc⟩ := mem_biUnion.mp h
      obtain ⟨w,hw,⟨u,hu,had⟩,_,rfl⟩ := mem_child.mp hc
      obtain ⟨hsize,hzero,hold⟩ := ih (n+1) (by omega) ha
      refine ⟨by simp [hw,hsize], mem_insert_of_mem hzero, ?_⟩
      intro _ v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact ⟨u,mem_insert_of_mem hu,had⟩
      · by_cases htwo : 2 ≤ n+1
        · obtain ⟨z,hz,hzv⟩ := hold htwo v hv
          exact ⟨z,mem_insert_of_mem hz,hzv⟩
        · have he : v=u := Finset.card_le_one.mp (by omega) _ hv _ hu
          exact ⟨w,mem_insert_self ..,he ▸ adj_symm had⟩

theorem tree_sub (n : ℕ) : grown true n ⊆ grown false n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => exact fun _ h => h
    | n+2 =>
      intro a ha
      obtain ⟨s,hs,hc⟩ := mem_biUnion.mp ha
      obtain ⟨v,hn,had,_,rfl⟩ := mem_child.mp hc
      exact mem_biUnion.mpr ⟨s,ih (n+1) (by omega) hs,mem_child.mpr ⟨v,hn,had,by simp,rfl⟩⟩

def Triangle (s : Shape) (v : Cell) : Prop :=
  ∃ u ∈ s, ∃ w ∈ s, Adj u w ∧ Adj u v ∧ Adj w v
theorem tree_no_triangle (n : ℕ) {s : Shape} (hs : s ∈ grown true n) :
    ∀ v ∈ s, ¬Triangle s v := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    match n with
    | 0 => simp [grown] at hs
    | 1 =>
      simp only [grown,mem_singleton] at hs
      subst s
      simp [Triangle,Adj]
    | n+2 =>
      obtain ⟨a,ha,hc⟩ := mem_biUnion.mp hs
      obtain ⟨q,hq,_,hu,rfl⟩ := mem_child.mp hc
      intro v hv ht
      obtain ⟨u,hus,w,hws,huw,huv,hwv⟩ := ht
      rcases mem_insert.mp hv with rfl|hva
      · have ua := (mem_insert.mp hus).resolve_left huv.1
        have wa := (mem_insert.mp hws).resolve_left hwv.1
        exact huw.1 (hu rfl _ ua _ wa huv hwv)
      rcases mem_insert.mp hus with rfl|hua
      · have wa := (mem_insert.mp hws).resolve_left (Ne.symm huw.1)
        exact hwv.1 (hu rfl _ wa _ hva (adj_symm huw) (adj_symm huv))
      rcases mem_insert.mp hws with rfl|hwa
      · exact huv.1 (hu rfl _ hua _ hva huw (adj_symm hwv))
      exact ih (n+1) (by omega) ha v hva ⟨u,hua,w,hwa,huw,huv,hwv⟩

export OMA.S_oeis_a397059 (orient)
export OMA.S_oeis_a397059 (orbit)
theorem orbit_self {s : Shape} (h : (0,0) ∈ s) : s ∈ orbit s := by
  apply mem_biUnion.mpr
  refine ⟨(0,0),h,mem_image.mpr ⟨0,mem_univ _,?_⟩⟩
  simpa [orient, Prod.ext_iff] using (Finset.image_id (s:=s))
theorem orbit_bound (s : Shape) : (orbit s).card ≤ 8*s.card := calc
  _ ≤ _ := card_biUnion_le
  _ ≤ ∑ _ ∈ s, 8 := by
    apply sum_le_sum
    intro u _
    exact Finset.card_image_le.trans (by simp)
  _ = _ := by simp [Nat.mul_comm]
export OMA.S_oeis_a397059 (count)

end
end Conjectures.Polyplet

/-! # Completing triangles in a king tree

Each cell of a tree with at least two cells is next to a vacant site that
would complete a triangle. After any set of these sites is added, all cells
belonging to triangles lie in the nine-site boxes of the additions.
-/
namespace Conjectures.Polyplet
open Finset
noncomputable section
open Classical

theorem corner {u v : Cell} (h : Adj u v) : ∃ w, Adj u w ∧ Adj v w := by
  -- The two off-edge corners, or a perpendicular step for an axial edge.
  by_cases hx : u.1 = v.1
  · refine ⟨(u.1+1,u.2),?_,?_⟩ <;> simp_all [Adj, Prod.ext_iff] <;> omega
  · by_cases hy : u.2=v.2
    · refine ⟨(u.1,u.2+1),?_,?_⟩ <;> simp_all [Adj, Prod.ext_iff] <;> omega
    · refine ⟨(u.1,v.2),?_,?_⟩ <;> simp_all [Adj, Prod.ext_iff] <;> omega

def sites (s : Shape) : Shape := (fringe s).filter fun v => v ∉ s ∧ Triangle s v
def marked (s : Shape) : Shape := s.filter (Triangle s)
theorem site_props {s : Shape} {v : Cell} (h : v ∈ sites s) : v ∉ s ∧ Triangle s v :=
  (mem_filter.mp h).2

theorem sites_large {n : ℕ} {s : Shape} (hs : s ∈ grown true n) (hn : 2 ≤ n) :
    n ≤ 9*(sites s).card := by
  have hc : s ⊆ fringe (sites s) := by
    intro v hv
    obtain ⟨u,hu,hav⟩ := (grown_props _ _ hs).2.2 hn v hv
    obtain ⟨w,huw,hvw⟩ := corner hav
    have tr : Triangle s w := ⟨u,hu,v,hv,hav,huw,hvw⟩
    have hw : w ∈ sites s := mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨v,hv,mem_box hvw⟩,fun h => tree_no_triangle n hs w h tr,tr⟩
    exact mem_biUnion.mpr ⟨w,hw,mem_box (adj_symm hvw)⟩
  rw [← (grown_props _ _ hs).1]
  exact (card_le_card hc).trans (fringe_bound _)

theorem union_grown {n : ℕ} {s : Shape} (hs : s ∈ grown true n)
    {d : Shape} (hd : d ⊆ sites s) : s ∪ d ∈ grown false (n+d.card) := by
  have hn : 0 < n := by
    by_contra! h
    have he : n=0 := by omega
    simp [he,grown] at hs
  induction d using Finset.induction_on with
  | empty => simpa using tree_sub n hs
  | @insert v d hv ih =>
    have hds : d ⊆ sites s := fun _ h => hd (mem_insert_of_mem h)
    have hvs := site_props (hd (mem_insert_self ..))
    obtain ⟨u,hu,w,_,_,huv,_⟩ := hvs.2
    have fresh : v ∉ s ∪ d := fun h => (mem_union.mp h).elim hvs.1 hv
    have hnext : insert v (s∪d) ∈ child false (s∪d) := mem_child.mpr
      ⟨v,fresh,⟨u,mem_union_left _ hu,huv⟩,by simp,rfl⟩
    have hp := ih hds
    have neq : n+d.card = (n+d.card-1)+1 := by omega
    rw [neq] at hp
    have hr : insert v (s∪d) ∈ grown false ((n+d.card-1)+2) :=
      mem_biUnion.mpr ⟨s∪d,hp,hnext⟩
    rw [card_insert_of_notMem hv,union_insert]
    rw [show n+(d.card+1)=(n+d.card-1)+2 by omega]
    exact hr

theorem new_marked {s d : Shape} (hd : d ⊆ sites s) : d ⊆ marked (s∪d) := by
  intro v hv
  obtain ⟨u,hu,w,hw,had,huv,hwv⟩ := (site_props (hd hv)).2
  exact mem_filter.mpr ⟨mem_union_right _ hv,u,mem_union_left _ hu,w,mem_union_left _ hw,had,huv,hwv⟩

theorem marked_bound {n : ℕ} {s d : Shape} (hs : s ∈ grown true n) :
    (marked (s∪d)).card ≤ 9*d.card := by
  have sub : marked (s∪d) ⊆ fringe d := by
    intro v hv
    obtain ⟨hval,u,hus,w,hws,had,huv,hwv⟩ := mem_filter.mp hv
    by_cases vd : v ∈ d
    · exact mem_biUnion.mpr ⟨v,vd,self_box _⟩
    by_cases ud : u ∈ d
    · exact mem_biUnion.mpr ⟨u,ud,mem_box huv⟩
    by_cases wd : w ∈ d
    · exact mem_biUnion.mpr ⟨w,wd,mem_box hwv⟩
    exact False.elim (tree_no_triangle n hs v ((mem_union.mp hval).resolve_right vd)
      ⟨u,(mem_union.mp hus).resolve_right ud,w,(mem_union.mp hws).resolve_right wd,had,huv,hwv⟩)
  exact (card_le_card sub).trans (fringe_bound _)

end
end Conjectures.Polyplet

/-! # Counting triangle decorations and bounding their multiplicities -/
namespace Conjectures.Polyplet
open Finset
noncomputable section
open Classical

theorem rooted_bound (t : Bool) (n : ℕ) : (grown t n).card ≤ (8*n)*count t n := by
  rw [card_eq_sum_card_image orbit (grown t n)]
  calc
    _ ≤ ∑ _ ∈ (grown t n).image orbit, 8*n := by
      apply sum_le_sum
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      have sub : ((grown t n).filter fun s => orbit s = orbit a) ⊆ orbit a := by
        intro s hs
        obtain ⟨h,he⟩ := mem_filter.mp hs
        rw [←he]
        exact orbit_self (grown_props _ _ h).2.1
      exact (card_le_card sub).trans (by simpa [(grown_props _ _ ha).1] using orbit_bound a)
    _ = _ := by simp [count,Nat.mul_comm]

def choices (n k : ℕ) : Finset (Shape × Shape) :=
  (grown true n).biUnion fun s => ((sites s).powersetCard k).image fun d => (s,d)

theorem mem_choices {n k : ℕ} {s d : Shape} : (s,d) ∈ choices n k ↔
    s ∈ grown true n ∧ d ⊆ sites s ∧ d.card = k := by
  simp [choices, Finset.mem_powersetCard]

theorem choose_lower (b k : ℕ) (hb : 0 < b) : b^k ≤ (b*k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : b*(k+1)-1+1=b*(k+1) := Nat.sub_add_cancel (Nat.mul_pos hb (Nat.succ_pos k))
    have hm : b*k ≤ b*(k+1)-1 := by rw [Nat.mul_succ]; omega
    have he := Nat.add_one_mul_choose_eq (b*(k+1)-1) k
    rw [ha] at he
    apply (Nat.le_of_mul_le_mul_right · (Nat.succ_pos k))
    calc
      b^(k+1)*(k+1) = (b*(k+1)) * b^k := by ring
      _ ≤ (b*(k+1)) * ((b*(k+1)-1).choose k) := Nat.mul_le_mul_left _ (ih.trans (Nat.choose_le_choose k hm))
      _ = _ := he

theorem choices_lower {n k b : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (hnk : 9*(b*k) ≤ n) :
    count true n * b^k ≤ (choices n k).card := by
  have sum := card_eq_sum_card_fiberwise (s:=choices n k) (t:=grown true n) (f:=Prod.fst)
    (by rintro ⟨s,d⟩ h; exact (mem_choices.mp h).1)
  rw [sum]
  have ht : count true n ≤ (grown true n).card := card_image_le
  calc
    _ ≤ (grown true n).card * b^k := Nat.mul_le_mul_right _ ht
    _ = ∑ _ ∈ grown true n, b^k := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro s hs
      have hsub : b*k ≤ (sites s).card := by have := sites_large hs hn; omega
      have hin : ((sites s).powersetCard k).image (fun d => (s,d)) ⊆
          (choices n k).filter (fun p => p.1=s) := by
        intro p hp
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨mem_choices.mpr ⟨hs,mem_powersetCard.mp hd⟩,rfl⟩
      have hcard := card_le_card hin
      rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_powersetCard] at hcard
      exact (choose_lower b k hb).trans ((Nat.choose_le_choose k hsub).trans hcard)

def glue (p : Shape × Shape) : Shape := p.1 ∪ p.2

theorem choices_upper (n k : ℕ) : (choices n k).card ≤ (grown false (n+k)).card * 512^k := by
  have hmap : (choices n k : Set (Shape × Shape)).MapsTo glue (grown false (n+k)) := by
    rintro ⟨s,d⟩ hp
    obtain ⟨hs,hd,he⟩ := mem_choices.mp hp
    simpa [glue,he] using union_grown hs hd
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _ ∈ grown false (n+k), 512^k := by
      apply sum_le_sum
      intro z hz
      let fiber := (choices n k).filter fun p => glue p=z
      change fiber.card ≤ _
      by_cases h : fiber.Nonempty
      · obtain ⟨⟨a,e⟩,hp⟩ := h
        obtain ⟨he,hz'⟩ := mem_filter.mp hp
        obtain ⟨ha,_,hecard⟩ := mem_choices.mp he
        have hsize : (marked z).card ≤ 9*k := by simpa [←hz',glue,hecard] using marked_bound (d:=e) ha
        have hsub : fiber ⊆ (marked z).powerset.image (fun d => (z \ d,d)) := by
          rintro ⟨s,d⟩ hsd
          obtain ⟨hc,hu⟩ := mem_filter.mp hsd
          obtain ⟨_,hd,_⟩ := mem_choices.mp hc
          change s∪d=z at hu
          rw [←hu]
          refine mem_image.mpr ⟨d,mem_powerset.mpr (new_marked hd),?_⟩
          have hdis : Disjoint s d := disjoint_left.mpr fun x hxs hxd => (site_props (hd hxd)).1 hxs
          simp [Finset.union_sdiff_cancel_right hdis]
        calc
          _ ≤ _ := card_le_card hsub
          _ ≤ (marked z).powerset.card := card_image_le
          _ = 2^(marked z).card := card_powerset ..
          _ ≤ 2^(9*k) := Nat.pow_le_pow_right (by decide) hsize
          _ = 512^k := by rw [pow_mul]; rfl
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    _ = _ := by simp

theorem free_inequality (b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    count true ((9*b)*k) * b^k ≤
      (8*((9*b+1)*k)) * count false ((9*b+1)*k) * 512^k := by
  let n := (9*b)*k
  have hn : 2 ≤ n := by dsimp [n]; have := Nat.mul_pos hb hk; nlinarith
  have he : n+k=(9*b+1)*k := by dsimp [n]; ring
  calc
    _ ≤ (choices n k).card := choices_lower hn hb (by dsimp [n]; rw [Nat.mul_assoc])
    _ ≤ (grown false (n+k)).card * 512^k := choices_upper n k
    _ ≤ ((8*(n+k))*count false (n+k)) * 512^k := Nat.mul_le_mul_right _ (rooted_bound _ _)
    _ = _ := by rw [he]

end
end Conjectures.Polyplet

/-! # An exponential counting inequality excludes a common growth rate -/
namespace Conjectures.Polyplet
open Filter
open scoped Topology

export OMA.S_oeis_a397059 (rate)

private theorem multi_atTop (c : ℕ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => c*k) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop a] with k hk
  exact hk.trans (by simpa using Nat.mul_le_mul_right k hc)

private theorem sampled {f : ℕ → ℕ} {L : ℝ} (hf : Tendsto (rate f) atTop (𝓝 L))
    (c : ℕ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => (f (c*k) : ℝ) ^ (k⁻¹ : ℝ)) atTop (𝓝 (L^c)) := by
  apply ((hf.comp (multi_atTop c hc)).pow c).congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  change ((f (c*k) : ℝ) ^ ((c*k : ℕ)⁻¹ : ℝ))^c = _
  rw [←Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

theorem incompatible {T A : ℕ → ℕ}
    (nonzero : ∀ n, 0<n → 0 < A n)
    (bound : ∀ b k : ℕ, 0 < b → 0 < k → T ((9*b)*k)*b^k ≤
      (8*((9*b+1)*k))*A ((9*b+1)*k)*512^k) :
    ¬∃ L : ℝ, Tendsto (rate T) atTop (𝓝 L) ∧ Tendsto (rate A) atTop (𝓝 L) := by
  rintro ⟨L,hT,hA⟩
  have hL : 1 ≤ L := by
    apply ge_of_tendsto hA
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply Real.one_le_rpow
    · exact_mod_cast nonzero n (by omega)
    · positivity
  obtain ⟨b,hb⟩ := exists_nat_gt (2048*L)
  have hbpos : 0 < b := by exact_mod_cast (show (0:ℝ) < b by linarith)
  let c := 9*b
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim : L^c*(b:ℝ) ≤ L^(c+1)*2048 := by
    apply le_of_tendsto_of_tendsto ((sampled hT c hc).mul_const (b:ℝ))
      ((sampled hA (c+1) (by omega)).mul_const 2048)
    filter_upwards [eventually_ge_atTop (8*(c+1)),eventually_ge_atTop 1] with k hbig hk
    have ht : k ≤ 2^k := Nat.lt_two_pow_self.le
    have hpoly : 8*((c+1)*k) ≤ 4^k := calc
      8*((c+1)*k) = (8*(c+1))*k := by ring
      _ ≤ 2^k*2^k := Nat.mul_le_mul (hbig.trans ht) ht
      _ = 4^k := by rw [←mul_pow]; rfl
    have hn : T (c*k)*b^k ≤ A ((c+1)*k)*2048^k := calc
      _ ≤ (8*((c+1)*k))*A ((c+1)*k)*512^k := bound b k hbpos (by omega)
      _ ≤ (4^k)*A ((c+1)*k)*512^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpoly)
      _ = _ := by rw [show (2048:ℕ)=4*512 by decide,mul_pow]; ring
    have hr : (T (c*k):ℝ)*(b:ℝ)^k ≤ (A ((c+1)*k):ℝ)*2048^k := by exact_mod_cast hn
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (T (c*k):ℝ)*(b:ℝ)^k) hr
      (by positivity : 0 ≤ (k⁻¹ : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast (by positivity) (by omega),
      Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hh
    exact hh
  have hpos : 0 < L^c := pow_pos (by linarith) _
  rw [pow_succ] at hlim
  have hb' : (b:ℝ) ≤ L*2048 := by nlinarith only [hlim,hpos,mul_pos hpos (show 0 < (b:ℝ)-L*2048 by linarith)]
  linarith

end Conjectures.Polyplet

/-! # Disproof of the proposed common exponential growth rate for tree polyplets -/
namespace Conjectures.Polyplet
open Finset Filter
open scoped Topology
noncomputable section
open Classical

theorem animals_nonempty (n : ℕ) : 0 < n → (grown false n).Nonempty := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => simp [grown]
    | n+2 =>
      intro _
      obtain ⟨s,hs⟩ := ih (n+1) (by omega) (by omega)
      have hroot := (grown_props _ _ hs).2.1
      obtain ⟨u,hu,hmax⟩ := s.exists_max_image Prod.fst ⟨_,hroot⟩
      let v : Cell := (u.1+1,u.2)
      have fresh : v ∉ s := fun h => (by have := hmax v h; dsimp [v] at this; omega)
      have had : Adj u v := by simp [Adj,v,Prod.ext_iff] <;> omega
      refine ⟨insert v s,mem_biUnion.mpr ⟨s,hs,mem_child.mpr ⟨v,fresh,⟨u,hu,had⟩,by simp,rfl⟩⟩⟩

theorem no_common_growth :
    ¬∃ L : ℝ, Tendsto (rate (count true)) atTop (𝓝 L) ∧
      Tendsto (rate (count false)) atTop (𝓝 L) :=
  incompatible (fun n hn => Finset.card_pos.mpr ((animals_nonempty n hn).image orbit)) free_inequality

end
end Conjectures.Polyplet

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a397059.main) :=
  Conjectures.Polyplet.no_common_growth
