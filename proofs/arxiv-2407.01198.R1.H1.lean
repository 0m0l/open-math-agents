import OMAReductions.R_arxiv_2407_01198_R1

/-!
A zero-weight cycle at minimum degree 2|A|−1.

This proves Theorem 2 of Ajit A. Diwan, https://arxiv.org/abs/2407.01198.
It uses the maximum-deficit induction from the merged R1 proof for groups of order two.
Instead of retaining the paths and disjointness data in Diwan's configuration D,
we retain translates of the same set of weights between three pairs of endpoints.
Only paths between the first two endpoints need to avoid the third endpoint.
-/

namespace Diwan

open OMA.S_arxiv_2407_01198 OMA.R_arxiv_2407_01198_R1
open Finset

variable {V A : Type} [AddCommGroup A] [Fintype A]
  {G : SimpleGraph V} {wv : V → A} {we : Sym2 V → A} {U T : Finset V}
  {x y z v : V} {a b c : A} {r : ℕ} {S : Finset A}

/-- The weights of simple paths using only the vertices of U. -/
noncomputable def links (G : SimpleGraph V) (wv : V → A) (we : Sym2 V → A)
    (U : Finset V) (x y : V) : Finset A := by
  classical
  exact univ.filter (fun a => ∃ P : G.Walk x y, P.IsPath ∧ (∀ t ∈ P.support, t ∈ U) ∧
    (P.support.map wv).sum + (P.edges.map we).sum = a)

lemma in_links : a ∈ links G wv we U x y ↔
    ∃ P : G.Walk x y, P.IsPath ∧ (∀ t ∈ P.support, t ∈ U) ∧
      (P.support.map wv).sum + (P.edges.map we).sum = a := by
  classical
  simp [links]

lemma flip (h : a ∈ links G wv we U x y) : a ∈ links G wv we U y x := by
  obtain ⟨P,hP,hU,rfl⟩ := in_links.mp h
  apply in_links.mpr
  refine ⟨P.reverse,hP.reverse,?_,?_⟩
  · simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hU
  · simp [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.edges_reverse]

lemma links_comm (G : SimpleGraph V) (wv : V → A) (we : Sym2 V → A) (U : Finset V)
    (x y : V) : links G wv we U x y = links G wv we U y x :=
  ext fun _ => ⟨flip,flip⟩

lemma grow (h : a ∈ links G wv we T x y) (ht : T ⊆ U) : a ∈ links G wv we U x y := by
  obtain ⟨P,hP,hU,rfl⟩ := in_links.mp h
  exact in_links.mpr ⟨P,hP,fun t ht' => ht (hU t ht'),rfl⟩

lemma direct (wv : V → A) (we : Sym2 V → A) (hx : x ∈ U) (hy : y ∈ U) (h : G.Adj x y) :
    wv x + we s(x,y) + wv y ∈ links G wv we U x y := by
  apply in_links.mpr
  refine ⟨SimpleGraph.Walk.cons h .nil, by simp [h.ne], ?_, ?_⟩
  · simp [hx,hy]
  · simp
    abel

lemma extend (h : a ∈ links G wv we T x y) (hvx : G.Adj v x)
    (hn : v ∉ T) (hv : v ∈ U) (ht : T ⊆ U) :
    a + (wv v + we s(v,x)) ∈ links G wv we U v y := by
  obtain ⟨P,hP,hU,rfl⟩ := in_links.mp h
  apply in_links.mpr
  refine ⟨.cons hvx P,hP.cons (fun hc => hn (hU _ hc)), ?_, ?_⟩
  · intro t h
    rcases List.mem_cons.mp h with rfl | h
    · exact hv
    · exact ht (hU _ h)
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
      List.sum_cons]
    abel

def Safe (G : SimpleGraph V) (wv : V → A) (we : Sym2 V → A) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → cycleWeight G wv we c ≠ 0

lemma forbidden (safe : Safe G wv we) (h : a ∈ links G wv we T x y) (hn : v ∉ T)
    (hxy : x ≠ y) (hx : G.Adj v x) (hy : G.Adj v y) :
    a + (wv v + we s(v,x)) ≠ -we s(v,y) := by
  obtain ⟨P,hP,hU,rfl⟩ := in_links.mp h
  obtain ⟨hc,hw⟩ := cons_concat_isCycle_and_weight wv we P hP hxy
    (fun h => hn (hU _ h)) hx hy.symm
  intro he
  apply safe _ _ hc
  rw [hw, show s(y,v) = s(v,y) from Sym2.eq_swap, add_assoc _ (wv v) (we s(v,x)),
    he, neg_add_cancel]

omit [Fintype A] in
/-- Every translate of S injects into a target containing that translate. -/
lemma rank {L : Finset A} (h : ∀ a ∈ S, a + b ∈ L) : S.card ≤ L.card := by
  classical
  exact card_le_card_of_injOn (fun a => a + b) (fun a ha => h a ha)
    (fun _ _ _ _ eq => add_right_cancel eq)

omit [Fintype A] in
lemma full {L : Finset A} (h : ∀ a ∈ S, a + b ∈ L) (bound : L.card ≤ S.card)
    (hc : c ∈ L) : ∃ a ∈ S, a + b = c := by
  classical
  have he : S.image (· + b) = L := eq_of_subset_of_card_le
    (image_subset_iff.mpr h) (by rwa [card_image_of_injective S (add_left_injective b)])
  rw [← he] at hc
  exact mem_image.mp hc

variable [DecidableEq V]

lemma raise_card (hv : v ∈ U) (hvx : G.Adj v x) (y : V) (wv : V → A) (we : Sym2 V → A) :
    (links G wv we (U.erase v) x y).card ≤ (links G wv we U v y).card :=
  rank (b := wv v + we s(v,x)) fun _ h => extend h hvx (notMem_erase _ _) hv (erase_subset _ _)

/-- A common set of r weights translated into the three families of paths.
The first family uses no vertex z. -/
def Fork (G : SimpleGraph V) (wv : V → A) (we : Sym2 V → A)
    (U : Finset V) (x y z : V) (r : ℕ) : Prop :=
  ∃ (S : Finset A) (b c d : A), S.card = r ∧
    (∀ a ∈ S, a + b ∈ links G wv we (U.erase z) x y) ∧
    (∀ a ∈ S, a + c ∈ links G wv we U x z) ∧
    (∀ a ∈ S, a + d ∈ links G wv we U y z)

lemma Fork.symm (h : Fork G wv we U x y z r) : Fork G wv we U y x z r := by
  obtain ⟨S,b,c,d,hr,hxy,hxz,hyz⟩ := h
  exact ⟨S,b,d,c,hr,fun a ha => flip (hxy a ha),hyz,hxz⟩

lemma Fork.mono (h : Fork G wv we T x y z r) (ht : T ⊆ U) : Fork G wv we U x y z r := by
  obtain ⟨S,b,c,d,hr,hxy,hxz,hyz⟩ := h
  exact ⟨S,b,c,d,hr,fun a ha => grow (hxy a ha) (erase_subset_erase _ ht),
    fun a ha => grow (hxz a ha) ht,fun a ha => grow (hyz a ha) ht⟩

lemma Fork.left (h : Fork G wv we (U.erase v) x y z r) (hv : v ∈ U) (hvz : v ≠ z)
    (hx : G.Adj v x) : Fork G wv we U v y z r := by
  obtain ⟨S,b,c,d,hr,hxy,hxz,hyz⟩ := h
  refine ⟨S,b + (wv v + we s(v,x)),c + (wv v + we s(v,x)),d,hr,?_,?_,
    fun a ha => grow (hyz a ha) (erase_subset _ _)⟩
  · intro a ha
    rw [← add_assoc]
    exact extend (hxy a ha) hx (fun h => notMem_erase _ _ (mem_of_mem_erase h))
      (mem_erase.mpr ⟨hvz,hv⟩) (erase_subset_erase _ (erase_subset _ _))
  · intro a ha
    rw [← add_assoc]
    exact extend (hxz a ha) hx (notMem_erase _ _) hv (erase_subset _ _)

lemma Fork.center (h : Fork G wv we (U.erase v) x y z r) (hv : v ∈ U)
    (hz : G.Adj v z) : Fork G wv we U x y v r := by
  obtain ⟨S,b,c,d,hr,hxy,hxz,hyz⟩ := h
  refine ⟨S,b,c + (wv v + we s(v,z)),d + (wv v + we s(v,z)),hr,
    fun a ha => grow (hxy a ha) (erase_subset _ _),?_,?_⟩
  · intro a ha
    rw [← add_assoc]
    exact flip (extend (flip (hxz a ha)) hz (notMem_erase _ _) hv (erase_subset _ _))
  · intro a ha
    rw [← add_assoc]
    exact flip (extend (flip (hyz a ha)) hz (notMem_erase _ _) hv (erase_subset _ _))

lemma fork_start (S : Finset A) (hS : S ⊆ links G wv we (U.erase v) x y)
    (hv : v ∈ U) (hx : G.Adj v x) (hy : G.Adj v y) : Fork G wv we U x y v S.card := by
  refine ⟨S,0,wv v + we s(v,y),wv v + we s(v,x),rfl,?_,?_,?_⟩
  · intro a ha
    rw [add_zero]
    exact hS ha
  · exact fun a ha => flip (extend (flip (hS ha)) hy (notMem_erase _ _) hv (erase_subset _ _))
  · exact fun a ha => flip (extend (hS ha) hx (notMem_erase _ _) hv (erase_subset _ _))

/-- If the three path families do not grow, two successive changes of endpoints
force exactly the weight needed to close a zero cycle. -/
lemma Fork.collapse (h : Fork G wv we (U.erase v) x y z r) (safe : Safe G wv we)
    (hv : v ∈ U) (hz : z ∈ U.erase v) (hxz : x ≠ z)
    (hvx : G.Adj v x) (hvz : G.Adj v z)
    (hvy : (links G wv we U v y).card ≤ r)
    (hzy : (links G wv we U z y).card ≤ r)
    (hvz' : (links G wv we U v z).card ≤ r) : False := by
  obtain ⟨S,b,c,d,rfl,hxy,hxz',hyz⟩ := h
  let p := b + (wv v + we s(v,x))
  let q := d + (wv v + we s(v,z))
  let t := c + (wv v + we s(v,x))
  let u := wv z + we s(v,z)
  have f (a) (ha : a ∈ S) : a + p ∈ links G wv we (U.erase z) v y := by
    dsimp [p]
    rw [← add_assoc]
    exact extend (hxy a ha) hvx (fun h => notMem_erase _ _ (mem_of_mem_erase h))
      (mem_erase.mpr ⟨hvz.ne,hv⟩) (erase_subset_erase _ (erase_subset _ _))
  have g (a) (ha : a ∈ S) : a + q ∈ links G wv we U v y := by
    dsimp [q]
    rw [← add_assoc]
    exact extend (flip (hyz a ha)) hvz (notMem_erase _ _) hv (erase_subset _ _)
  have j (a) (ha : a ∈ S) : a + (p + u) ∈ links G wv we U z y := by
    rw [← add_assoc]
    dsimp [u]
    rw [show s(v,z) = s(z,v) from Sym2.eq_swap]
    exact extend (f a ha) hvz.symm (notMem_erase _ _) (mem_of_mem_erase hz) (erase_subset _ _)
  have l (a) (ha : a ∈ S) : a + t ∈ links G wv we U v z := by
    dsimp [t]
    rw [← add_assoc]
    exact extend (hxz' a ha) hvx (notMem_erase _ _) hv (erase_subset _ _)
  obtain ⟨a,ha,ea⟩ := full l hvz' (direct wv we hv (mem_of_mem_erase hz) hvz)
  obtain ⟨a',ha',ea'⟩ := full g hvy (grow (f a ha) (erase_subset _ _))
  obtain ⟨a'',ha'',ea''⟩ := full j hzy (grow (flip (hyz a' ha')) (erase_subset _ _))
  have he : a'' + u + (wv v + we s(v,z)) = a := by
    have e : a'' + u + (wv v + we s(v,z)) + p = a + p := by
      calc
        _ = a'' + (p + u) + (wv v + we s(v,z)) := by abel
        _ = _ := by rw [ea'', add_assoc]; exact ea'
    exact add_right_cancel e
  apply forbidden safe (hxz' a'' ha'') (notMem_erase _ _) hxz hvx hvz
  calc
    _ = a + t - (u + (wv v + we s(v,z))) := by rw [← he]; dsimp [t]; abel
    _ = _ := by rw [ea]; dsimp [u]; abel

lemma single_paths (safe : Safe G wv we) (hv : v ∈ U) (hy : y ∈ U.erase v)
    (hx : x ∈ U.erase v) (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (ha : a ∈ links G wv we (U.erase v) x y)
    (p : (links G wv we U x y).card ≤ 1) (q : (links G wv we U v y).card ≤ 1)
    (s : (links G wv we U v x).card ≤ 1) : False := by
  have hxU := mem_of_mem_erase hx
  have hyU := mem_of_mem_erase hy
  have e₁ := card_le_one_iff.mp p (grow ha (erase_subset _ _))
    (extend (direct wv we (mem_erase.mpr ⟨hvx.ne,hv⟩) (mem_erase.mpr ⟨hxy.symm,hyU⟩) hvy)
      hvx.symm (notMem_erase _ _) hxU (erase_subset _ _))
  rw [show s(x,v) = s(v,x) from Sym2.eq_swap] at e₁
  have e₂ := card_le_one_iff.mp q
    (extend ha hvx (notMem_erase _ _) hv (erase_subset _ _)) (direct wv we hv hyU hvy)
  have e₃ := card_le_one_iff.mp s
    (extend (flip ha) hvy (notMem_erase _ _) hv (erase_subset _ _)) (direct wv we hv hxU hvx)
  apply forbidden safe ha (notMem_erase _ _) hxy hvx hvy
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (wv v + we s(v,y) + wv y + (wv x + we s(v,x)) - a) +
        (a + (wv v + we s(v,x)) - (wv v + we s(v,y) + wv y)) +
        (a + (wv v + we s(v,y)) - (wv v + we s(v,x) + wv x)) := by abel
    _ = _ := by
      rw [e₂, e₃, sub_self, sub_self, ← e₁, sub_self, add_zero, add_zero]

lemma not_all (safe : Safe G wv we) (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (U : Finset V) : (links G wv we (U.erase v) x y).card < Fintype.card A := by
  classical
  by_contra! h
  have he : links G wv we (U.erase v) x y = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ])
  have ha : -we s(v,y) - (wv v + we s(v,x)) ∈ links G wv we (U.erase v) x y := by
    rw [he]; exact mem_univ _
  exact forbidden safe ha (notMem_erase _ _) hxy hvx hvy (sub_add_cancel _ _)

/-- The three conditions rule out, respectively, type A, types B and C
(with rank one for type B), and type D. -/
structure Clear (G : SimpleGraph V) (wv : V → A) (we : Sym2 V → A)
    (U : Finset V) (m : V → ℕ) : Prop where
  solo : ∀ x ∈ U, m x + 1 < 2 * Fintype.card A
  pair : ∀ {x y : V} {r : ℕ}, x ∈ U → y ∈ U → x ≠ y → 1 ≤ r → r ≤ Fintype.card A →
    2 * Fintype.card A + (if r = 1 then 0 else 1) ≤ m x + 2 * r →
    2 * Fintype.card A + (if r = 1 then 0 else 1) ≤ m y + 2 * r →
    (links G wv we U x y).card < r
  triple : ∀ {x y z : V} {r : ℕ}, x ∈ U → y ∈ U → z ∈ U → x ≠ y → x ≠ z → y ≠ z →
    2 ≤ r → r < Fintype.card A →
    2 * Fintype.card A ≤ m x + 2 * r + 1 →
    2 * Fintype.card A ≤ m y + 2 * r →
    2 * Fintype.card A ≤ m z + 2 * r →
    Fork G wv we U x y z r → False

variable {m : V → ℕ} [DecidableRel G.Adj]

def bump (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℕ) (v x : V) : ℕ :=
  if G.Adj v x then m x + 1 else m x

lemma Clear.extend_pair (safe : Safe G wv we) (hk : 3 ≤ Fintype.card A)
    (h : Clear G wv we U m) (hv : v ∈ U) (hm : ∀ w ∈ U, m w ≤ m v)
    (hx : x ∈ U.erase v) (hy : y ∈ U.erase v) (hxy : x ≠ y)
    (hr : 1 ≤ r) (hrk : r ≤ Fintype.card A)
    (mx : 2 * Fintype.card A + (if r = 1 then 0 else 1) ≤ bump G m v x + 2 * r)
    (my : 2 * Fintype.card A + (if r = 1 then 0 else 1) ≤ bump G m v y + 2 * r) :
    (links G wv we (U.erase v) x y).card < r := by
  have hxU := mem_of_mem_erase hx
  have hyU := mem_of_mem_erase hy
  have ax := hm x hxU
  have ay := hm y hyU
  have ex := (mem_erase.mp hx).1.symm
  have ey := (mem_erase.mp hy).1.symm
  unfold bump at mx my
  by_cases hvx : G.Adj v x
  · rw [if_pos hvx] at mx
    by_cases hvy : G.Adj v y
    · rw [if_pos hvy] at my
      by_contra! hh
      by_cases hr1 : r = 1
      · subst r
        simp only [↓reduceIte] at mx my
        obtain ⟨a,ha⟩ := card_pos.mp hh
        have hpair := fun {i j : V} (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
            (mi : 2 * Fintype.card A ≤ m i + 3) (mj : 2 * Fintype.card A ≤ m j + 3) =>
          h.pair (r := 2) hi hj hne (by omega) (by omega) (by simp; omega) (by simp; omega)
        exact single_paths safe hv hy hx hxy hvx hvy ha
          (Nat.le_of_lt_succ (hpair hxU hyU hxy (by omega) (by omega)))
          (Nat.le_of_lt_succ (hpair hv hyU ey (by omega) (by omega)))
          (Nat.le_of_lt_succ (hpair hv hxU ex (by omega) (by omega)))
      · rw [if_neg hr1] at mx my
        have hh' := not_all safe hxy hvx hvy U
        obtain ⟨S,hsub,hcard⟩ := exists_subset_card_eq hh
        have hf := fork_start S hsub hv hvx hvy
        rw [hcard] at hf
        exact h.triple hxU hyU hv hxy ex.symm ey.symm (by omega) (by omega)
          (by omega) (by omega) (by omega) hf
    · rw [if_neg hvy] at my
      exact lt_of_le_of_lt (raise_card hv hvx y wv we)
        (h.pair hv hyU ey hr hrk (by omega) my)
  · rw [if_neg hvx] at mx
    by_cases hvy : G.Adj v y
    · rw [links_comm]
      exact lt_of_le_of_lt (raise_card hv hvy x wv we)
        (h.pair hv hxU ex hr hrk (by omega) mx)
    · rw [if_neg hvy] at my
      exact lt_of_le_of_lt (card_le_card fun _ ha => grow ha (erase_subset _ _))
        (h.pair hxU hyU hxy hr hrk mx my)

lemma Clear.extend_triple (safe : Safe G wv we) (h : Clear G wv we U m)
    (hv : v ∈ U) (hm : ∀ w ∈ U, m w ≤ m v)
    (hx : x ∈ U.erase v) (hy : y ∈ U.erase v) (hz : z ∈ U.erase v)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hr : 2 ≤ r) (hrk : r < Fintype.card A)
    (mx : 2 * Fintype.card A ≤ bump G m v x + 2 * r + 1)
    (my : 2 * Fintype.card A ≤ bump G m v y + 2 * r)
    (mz : 2 * Fintype.card A ≤ bump G m v z + 2 * r)
    (hf : Fork G wv we (U.erase v) x y z r) : False := by
  have hxU := mem_of_mem_erase hx
  have hyU := mem_of_mem_erase hy
  have hzU := mem_of_mem_erase hz
  have ay := hm y hyU
  have az := hm z hzU
  have ex := (mem_erase.mp hx).1.symm
  have ey := (mem_erase.mp hy).1.symm
  have ez := (mem_erase.mp hz).1.symm
  have hpair {i j : V} (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
      (mi : 2 * Fintype.card A ≤ m i + 2 * r + 1)
      (mj : 2 * Fintype.card A ≤ m j + 2 * r + 1) :
      (links G wv we U i j).card ≤ r := by
    exact Nat.le_of_lt_succ (h.pair (r := r + 1) hi hj hne (by omega) hrk
      (by rw [if_neg (by omega)]; omega) (by rw [if_neg (by omega)]; omega))
  unfold bump at mx my mz
  by_cases hvz : G.Adj v z
  · rw [if_pos hvz] at mz
    have cz : 2 * Fintype.card A ≤ m z + 2 * r + 1 := by omega
    have cv : 2 * Fintype.card A ≤ m v + 2 * r + 1 := by omega
    by_cases hvx : G.Adj v x
    · have cy : 2 * Fintype.card A ≤ m y + 2 * r + 1 := by split at my <;> omega
      exact hf.collapse safe hv hz hxz hvx hvz
        (hpair hv hyU ey cv cy) (hpair hzU hyU hyz.symm cz cy) (hpair hv hzU ez cv cz)
    rw [if_neg hvx] at mx
    by_cases hvy : G.Adj v y
    · exact hf.symm.collapse safe hv hz hyz hvy hvz
        (hpair hv hxU ex cv mx) (hpair hzU hxU hxz.symm cz mx) (hpair hv hzU ez cv cz)
    rw [if_neg hvy] at my
    exact h.triple hxU hyU hv hxy ex.symm ey.symm hr hrk mx my (by omega) (hf.center hv hvz)
  rw [if_neg hvz] at mz
  have cv : 2 * Fintype.card A ≤ m v + 2 * r := by omega
  by_cases hvx : G.Adj v x
  · have cy : 2 * Fintype.card A ≤ m y + 2 * r + 1 := by split at my <;> omega
    exact h.triple hyU hv hzU ey.symm hyz ez hr hrk cy cv mz (hf.left hv ez hvx).symm
  rw [if_neg hvx] at mx
  by_cases hvy : G.Adj v y
  · exact h.triple hxU hv hzU ex.symm hxz ez hr hrk mx cv mz (hf.symm.left hv ez hvy).symm
  rw [if_neg hvy] at my
  exact h.triple hxU hyU hzU hxy hxz hyz hr hrk mx my mz (hf.mono (erase_subset _ _))

lemma Clear.erase (safe : Safe G wv we) (hk : 3 ≤ Fintype.card A)
    (h : Clear G wv we U m) (hv : v ∈ U) (hm : ∀ w ∈ U, m w ≤ m v) :
    Clear G wv we (U.erase v) (bump G m v) := by
  refine ⟨?_, fun {_ _ _} => h.extend_pair safe hk hv hm,
    fun {_ _ _ _} => h.extend_triple safe hv hm⟩
  intro x hx
  have hxU := mem_of_mem_erase hx
  have h₀ := h.solo x hxU
  unfold bump
  split
  · rename_i hax
    by_contra! h'
    have hmx := hm x hxU
    have hp := h.pair (r := 1) hv hxU hax.ne (by omega) (by omega)
      (by simp; omega) (by simp; omega)
    have hpos := card_pos.mpr (show (links G wv we U v x).Nonempty from
      ⟨_, direct wv we hv hxU hax⟩)
    omega
  · exact h₀

lemma descent {U : Finset V} {m : V → ℕ} (safe : Safe G wv we) (hk : 3 ≤ Fintype.card A)
    (h : Clear G wv we U m) (hne : U.Nonempty)
    (hdeg : ∀ x ∈ U, 2 * Fintype.card A ≤ (U.filter (G.Adj x)).card + m x + 1) :
    False := by
  obtain ⟨v,hv,hm⟩ := exists_max_image U m hne
  have hn : (U.erase v).Nonempty := by
    have d := hdeg v hv
    have s := h.solo v hv
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U.filter (G.Adj v)).card by omega)
    obtain ⟨hxu,hxv⟩ := mem_filter.mp hx
    exact ⟨x, mem_erase.mpr ⟨hxv.ne.symm,hxu⟩⟩
  apply descent safe hk (h.erase safe hk hv hm) hn
  intro x hx
  have d := hdeg x (mem_of_mem_erase hx)
  have he : (U.erase v).filter (G.Adj x) = (U.filter (G.Adj x)).erase v := by
    ext y
    simp only [mem_filter,mem_erase]
    tauto
  rw [he]
  unfold bump
  split
  · rename_i hax
    rw [card_erase_of_mem (mem_filter.mpr ⟨hv,hax.symm⟩)]
    omega
  · rename_i hax
    have hvf : v ∉ U.filter (G.Adj x) := fun hc => hax (mem_filter.mp hc).2.symm
    rw [erase_eq_of_notMem hvf]
    exact d
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hv

end Diwan

open OMA.S_arxiv_2407_01198 Finset

theorem OMA.solution : OMA.R_arxiv_2407_01198_R1.H1 := by
  intro A _ _ n G _ wv we hconn hk hdeg
  have hstart : Diwan.Clear G wv we univ (fun _ => 0) := by
    constructor
    · intro x _
      omega
    · intro x y r _ _ _ hr hrk mx _
      split at mx <;> omega
    · intro x y z r _ _ _ _ _ _ _ hrk mx _ _ _
      omega
  by_contra! hs
  have : Nonempty (Fin n) := hconn.nonempty
  apply Diwan.descent hs hk hstart univ_nonempty
  intro x _
  rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
  have := G.minDegree_le_degree x
  omega
