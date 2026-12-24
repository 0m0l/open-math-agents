import OMAStatements.S_mo_110331
open OMA.S_mo_110331
namespace OMA.S_mo_110331.Cayley
noncomputable section
open Finsupp
variable {I G X R : Type} [Group G]

lemma mass_single (i : I) : mass (Finsupp.single i 1) = 1 := by simp [mass]
lemma mass_zero : mass (0 : Chain I) = 0 := by simp [mass]
lemma mass_pos {x : Chain I} (h : x ≠ 0) : 0 < mass x := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi,
    Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp hi)⟩

lemma mass_neg (x : Chain I) : mass (-x) = mass x := by simp [mass, Finsupp.sum]

lemma mass_add (x y : Chain I) : mass (x+y) ≤ mass x + mass y := by
  classical
  unfold mass
  rw [sum_of_support_subset _ (Finsupp.support_add : (x+y).support ⊆ x.support ∪ y.support) _ (by simp),
      sum_of_support_subset x Finset.subset_union_left _ (by simp),
      sum_of_support_subset y Finset.subset_union_right _ (by simp), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

lemma peel (x : Chain I) (i : I) (n : ℤ) (h : (x i - n).natAbs + 1 = (x i).natAbs) :
    mass (x - single i n) + 1 = mass x := by
  classical
  have hi : i ∈ x.support := by
    rw [mem_support_iff]
    omega
  have hs : (x - single i n).support ⊆ x.support := by
    intro j hj
    by_cases e : j = i
    · exact e.symm ▸ hi
    · simpa [mem_support_iff, single_apply, Ne.symm e] using hj
  unfold mass
  rw [sum_of_support_subset _ hs _ (by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add x.support (fun j => (x j).natAbs) hi,
    add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp [Ne.symm (Finset.mem_erase.mp hj).1]
  · simpa using h

variable (P : Pres G X R)
lemma bd_single (g : G) (r : R) :
    boundary P (Finsupp.single (g,r) 1) = path P g (P.rel r) := by simp [boundary]

lemma fin_app (g : G) (u v : Word X) :
    finish P g (u++v) = finish P (finish P g u) v := List.foldl_append

lemma path_app (g : G) (u v : Word X) :
    path P g (u++v) = path P g u + path P (finish P g u) v := by
  induction u generalizing g with
  | nil => simp [path, finish]
  | cons a u ih => simp [path, ih, finish, add_assoc]

lemma fin_mul (g h : G) (u : Word X) :
    finish P (g*h) u = g * finish P h u := by
  induction u generalizing h with
  | nil => rfl
  | cons a u ih =>
    have e : step P (g*h) a = g * step P h a := by simp [step, mul_assoc, mul_ite]
    change finish P (step P (g*h) a) u = g * finish P (step P h a) u
    rw [e, ih]

lemma loop_at {w : Word X} (h : finish P 1 w = 1) (g : G) : finish P g w = g := by
  simpa [h] using fin_mul P g 1 w

lemma deriv_fill (hr : ∀ r, finish P 1 (P.rel r) = 1)
    {u v : Word X} {n : ℕ} (d : Deriv P u v n) (g : G) :
    finish P g u = finish P g v ∧
    ∃ z, boundary P z = path P g u - path P g v ∧ mass z ≤ n := by
  induction d generalizing g with
  | refl => exact ⟨rfl, 0, by simp, by simp [mass_zero]⟩
  | cancel x b =>
    refine ⟨?_, 0, ?_, by simp [mass_zero]⟩ <;> cases b <;>
      simp [finish, path, edge, step]
  | cell r =>
    exact ⟨loop_at P (hr r) g, single (g,r) 1, by simp [bd_single, path], (mass_single _).le⟩
  | symm _ ih =>
    obtain ⟨e,z,h,l⟩ := ih g
    exact ⟨e.symm,-z, by rw [map_neg,h,neg_sub], by rwa [mass_neg]⟩
  | trans _ _ ih ij =>
    obtain ⟨e,z,h,l⟩ := ih g
    obtain ⟨f,y,j,m⟩ := ij g
    exact ⟨e.trans f,z+y, by rw [map_add,h,j]; abel,
      (mass_add z y).trans (Nat.add_le_add l m)⟩
  | @cat u v w t n m _ _ ih ij =>
    obtain ⟨e,z,h,l⟩ := ih g
    obtain ⟨f,y,j,b⟩ := ij (finish P g v)
    exact ⟨by rw [fin_app,fin_app,e,f],z+y, by rw [map_add,h,j,path_app,path_app,e]; abel,
      (mass_add z y).trans (Nat.add_le_add l b)⟩

def flow : Chain (G × X) →+ Chain G :=
  liftAddHom fun i => (smulAddHom ℤ _).flip
    (single (i.1 * P.gen i.2) (1 : ℤ) - single i.1 1)

lemma flow_edge (g : G) (a : X × Bool) :
    flow P (edge P g a) = single (step P g a) 1 - single g 1 := by
  rcases a with ⟨x,b⟩
  cases b <;> simp [edge,step] <;> simp [flow]

lemma flow_path (g : G) (w : Word X) :
    flow P (path P g w) = single (finish P g w) 1 - single g 1 := by
  induction w generalizing g with
  | nil => simp [path,finish]
  | cons a w ih =>
    rw [path,map_add,flow_edge,ih]
    change _ = single (finish P (step P g a) w) 1 - _
    abel

lemma flow_bd (hr : ∀ r, finish P 1 (P.rel r) = 1) (x : Chain (G × R)) :
    flow P (boundary P x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single i n =>
    rcases i with ⟨g,r⟩
    have he : single (g,r) n = n • single (g,r) (1 : ℤ) := by simp [-Finsupp.single_smul]
    rw [he,map_zsmul,bd_single,map_zsmul,flow_path,loop_at P (hr r),sub_self,smul_zero]

def usable (c : Chain (G × X)) (g : G) :=
  ∃ a, mass (c - edge P g a) + 1 = mass c

lemma pos_edge (c : Chain (G × X)) (g : G) (x : X) (h : 0 < c (g,x)) :
    usable P c g := by
  refine ⟨(x,true), ?_⟩
  simp only [edge, if_true]
  exact peel c (g,x) 1 (by omega)

lemma neg_edge (c : Chain (G × X)) (g : G) (x : X) (h : c (g,x) < 0) :
    usable P c (g * P.gen x) := by
  refine ⟨(x,false), ?_⟩
  simpa [edge,step,Finsupp.single_neg] using peel c (g,x) (-1) (by omega)

lemma some_edge (c : Chain (G × X)) (hc : c ≠ 0) : ∃ g, usable P c g := by
  obtain ⟨⟨g,x⟩,hi⟩ := support_nonempty_iff.mpr hc
  rcases lt_or_gt_of_ne (mem_support_iff.mp hi) with h|h
  · exact ⟨_, neg_edge P c g x h⟩
  · exact ⟨_, pos_edge P c g x h⟩

lemma outgoing (c : Chain (G × X)) (s : G) (h : flow P c s < 0) : usable P c s := by
  classical
  by_contra hn
  apply (not_le.mpr h)
  rw [flow,liftAddHom_apply,Finsupp.sum_apply]
  apply Finset.sum_nonneg
  rintro ⟨g,x⟩ _
  have h1 : g = s → c (g,x) ≤ 0 := by
    rintro rfl
    exact le_of_not_gt fun h' => hn (pos_edge P c _ x h')
  have h2 : g * P.gen x = s → 0 ≤ c (g,x) := by
    rintro rfl
    exact le_of_not_gt fun h' => hn (neg_edge P c _ x h')
  by_cases a : g = s <;> by_cases b : g * P.gen x = s <;>
    simp [single_apply,a,b] at h1 h2 ⊢ <;> omega

/-- Keep a path in progress. Once it closes, fill it and restart at
any remaining edge. Each recursive call consumes one unit of mass. -/
lemma assemble (K : ℕ) (fill : ∀ g w, finish P g w = g →
    ∃ z, boundary P z = path P g w ∧ mass z ≤ K * w.length)
    (c : Chain (G × X)) (g : G) (w : Word X)
    (hc : flow P (path P g w + c) = 0) :
    ∃ z, boundary P z = path P g w + c ∧ mass z ≤ K * (w.length + mass c) := by
  classical
  by_cases he : finish P g w = g
  · obtain ⟨z,hz,lz⟩ := fill g w he
    by_cases h0 : c = 0
    · subst c
      exact ⟨z, by simpa, by simpa [mass_zero] using lz⟩
    obtain ⟨s,a,ha⟩ := some_edge P c h0
    have eq : path P s [a] + (c - edge P s a) = c := by rw [path,path]; abel
    have hf : flow P (path P s [a] + (c - edge P s a)) = 0 := by
      rw [eq]
      simpa [map_add,flow_path,he] using hc
    obtain ⟨y,hy,ly⟩ := assemble K fill (c - edge P s a) s [a] hf
    rw [eq] at hy
    rw [List.length_singleton, Nat.add_comm 1, ha] at ly
    refine ⟨z+y, by rw [map_add,hz,hy], ?_⟩
    rw [Nat.mul_add]
    exact (mass_add _ _).trans (Nat.add_le_add lz ly)
  · have hn : flow P c (finish P g w) < 0 := by
      rw [map_add, flow_path] at hc
      have hh := DFunLike.congr_fun hc (finish P g w)
      simp [Ne.symm he] at hh
      omega
    obtain ⟨a,ha⟩ := outgoing P c _ hn
    have eq : path P g (w++[a]) + (c - edge P (finish P g w) a) = path P g w + c := by
      rw [path_app,path,path]
      abel
    obtain ⟨z,hz,lz⟩ := assemble K fill (c - edge P (finish P g w) a) g (w++[a]) (by rwa [eq])
    refine ⟨z,hz.trans eq,?_⟩
    rw [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1,ha] at lz
    exact lz
termination_by mass c
decreasing_by all_goals omega

lemma linear_fill (H : Hyper P) :
    ∃ K : ℕ, ∀ x, ∃ z, boundary P z = boundary P x ∧ mass z ≤ K * mass (boundary P x) := by
  obtain ⟨_,hr,K,hK⟩ := H
  have fill : ∀ g w, finish P g w = g →
      ∃ z, boundary P z = path P g w ∧ mass z ≤ K * w.length := by
    intro g w hw
    have e : finish P 1 w = 1 := by
      apply mul_left_cancel (a := g)
      rw [← fin_mul,mul_one,hw]
    obtain ⟨n,d,b⟩ := hK w e
    obtain ⟨_,z,hz,lz⟩ := deriv_fill P hr d g
    exact ⟨z,by simpa [path] using hz,lz.trans b⟩
  refine ⟨K,fun x => ?_⟩
  simpa [path] using assemble P K fill (boundary P x) 1 [] (by simp [path,flow_bd P hr])

lemma strict_ne (k : ℝ) : strictC P k ≠ piTwo P := by
  intro e
  have h : (0 : Chain (G × R)) ∈ piTwo P := map_zero _
  have hs : (0 : Chain (G × R)) ∈ strictC P k := e.symm ▸ h
  simpa [mass_zero] using hs 0 h

lemma stable (H : Hyper P) : stabilizes (augmentedC P) (piTwo P) := by
  obtain ⟨K,hK⟩ := linear_fill P H
  refine ⟨K,fun k hk => Set.Subset.antisymm ?_ Set.subset_union_left⟩
  rintro x (hx|hx)
  · exact hx
  obtain ⟨z,hz,lz⟩ := hK x
  have hy : z-x ∈ piTwo P := by
    change boundary P _ = 0
    rw [map_sub,hz,sub_self]
  have hi := hx _ hy
  rw [show x+(z-x) = z by abel] at hi
  have le : (mass z : ℝ) ≤ (K : ℝ) * mass (boundary P x) := by exact_mod_cast lz
  exact False.elim (hi.not_ge (le.trans (mul_le_mul_of_nonneg_right hk.le (by positivity))))

namespace Pairs
abbrev Rel := Bool ⊕ ((Bool × Bool) × (Bool × Bool))
abbrev Diagram := Chain (Unit × Rel)

-- Kill both generators and include every ordered pair of signed letters.
def presentation : Pres Unit Bool Rel where
  gen := fun _ => 1
  rel := Sum.elim (fun x => [(x,true)]) (fun ab => [ab.1,ab.2])

lemma letter (a : Bool × Bool) : Deriv presentation [a] [] 1 := by
  rcases a with ⟨x,b⟩
  have hp : Deriv presentation [(x,true)] [] 1 := Deriv.cell (P := presentation) (Sum.inl x)
  cases b
  · have h : Deriv presentation [(x,false),(x,true)] [(x,false)] 1 :=
      Deriv.cat (show Deriv presentation [(x,false)] [(x,false)] 0 from .refl _) hp
    exact h.symm.trans (.cancel x false)
  · exact hp

lemma nullWord (w : Word Bool) : Deriv presentation w [] w.length := by
  induction w with
  | nil => exact .refl []
  | cons a w ih =>
    rw [List.length_cons, Nat.add_comm]
    exact (letter a).cat ih

lemma hyper : Hyper presentation := by
  refine ⟨fun g => ⟨[], Subsingleton.elim _ _⟩, fun r => Subsingleton.elim _ _,
    1, fun w _ => ⟨w.length, nullWord w, ?_⟩⟩
  simp


lemma pair_fill (a b : Bool × Bool) :
    ∃ z, boundary presentation z = edge presentation 1 a + edge presentation 1 b ∧
      mass z ≤ 1 := by
  refine ⟨single (1, Sum.inr (a,b)) 1, ?_, (mass_single _).le⟩
  rw [bd_single]
  change path presentation 1 [a,b] = _
  rw [path,path,path,add_zero,show step presentation 1 a = 1 from Subsingleton.elim _ _]

/-- Peel pairs of signed edges, each filled by one two-letter relator. -/
lemma even_fill (c : Chain (Unit × Bool)) (h : Even (mass c)) :
    ∃ z, boundary presentation z = c ∧ 2 * mass z ≤ mass c := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing c with
  | zero =>
    have hc : c = 0 := by
      by_contra hne
      have hp := mass_pos hne
      omega
    subst c
    exact ⟨0, map_zero _, by simp [mass_zero]⟩
  | succ n ih =>
    have hc : c ≠ 0 := by
      intro he
      rw [he, mass_zero] at hn
      omega
    obtain ⟨g, a, ha⟩ := some_edge presentation c hc
    rw [show g = 1 from Subsingleton.elim _ _] at ha
    let d := c - edge presentation 1 a
    change mass d + 1 = mass c at ha
    have hd : d ≠ 0 := by
      intro he
      rw [he, mass_zero] at ha
      omega
    obtain ⟨g', b, hb⟩ := some_edge presentation d hd
    rw [show g' = 1 from Subsingleton.elim _ _] at hb
    obtain ⟨y, hy, ly⟩ := ih (d - edge presentation 1 b) (by omega)
    obtain ⟨z, hz, lz⟩ := pair_fill a b
    refine ⟨z + y, ?_, ?_⟩
    · rw [map_add, hz, hy]
      unfold d
      abel
    · have hl := mass_add z y
      omega
lemma twice (x : Chain (Unit × (Bool ⊕ ((Bool × Bool) × (Bool × Bool))))) :
    mass (boundary presentation x) ≤ 2 * mass x := by
  by_cases hx : x = 0
  · simp [hx, mass_zero]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  have he : ∀ g a, mass (edge presentation g a) = 1 := by
    rintro g ⟨a,b⟩
    cases b <;> simp [edge, mass_neg, mass_single]
  have hb : mass (boundary presentation (single i 1)) ≤ 2 := by
    rcases i with ⟨g,r⟩
    rw [bd_single]
    cases r with
    | inl a =>
      change mass (path presentation g [(a,true)]) ≤ 2
      simp [path, he]
    | inr ab =>
      change mass (path presentation g [ab.1,ab.2]) ≤ 2
      rw [path, path, path, add_zero]
      exact (mass_add _ _).trans (by simp [he])
  have hc : ∃ z, mass (x-z) + 1 = mass x ∧ mass (boundary presentation z) ≤ 2 := by
    rcases lt_or_gt_of_ne (Finsupp.mem_support_iff.mp hi) with hn | hp
    · refine ⟨single i (-1), peel x i (-1) (by omega), ?_⟩
      rw [Finsupp.single_neg, map_neg, mass_neg]
      exact hb
    · exact ⟨single i 1, peel x i 1 (by omega), hb⟩
  obtain ⟨z,hz,hb'⟩ := hc
  have ih := twice (x-z)
  have ht := mass_add (boundary presentation (x-z)) (boundary presentation z)
  rw [← map_add, sub_add_cancel] at ht
  omega
termination_by mass x
decreasing_by omega


abbrev B := boundary presentation
lemma coords (c : Chain (Unit × Bool)) :
    mass c = (c (1,false)).natAbs + (c (1,true)).natAbs := by
  classical
  have hs : c.support ⊆ {(1,false),(1,true)} := by
    rintro ⟨⟨⟩,b⟩ _
    cases b <;> simp
  unfold mass
  rw [sum_of_support_subset _ hs _ (by simp)]
  simp

lemma scalar (a : Chain Unit) (x : Diagram) : ringAct a x = a 1 • x := by
  have ha : a = single 1 (a 1) := by
    apply Finsupp.ext
    intro i
    rw [show i = 1 from Subsingleton.elim _ _]
    simp
  unfold ringAct
  conv_lhs => rw [ha]
  rw [Finsupp.sum_single_index (by simp)]
  rw [show (fun i : Unit × Rel => ((1 : Unit)*i.1,i.2)) = id by
        funext i; simp, Finsupp.mapDomain_id]

lemma odd_mass {x : Diagram} (hx : x ∈ augmentedC presentation (1/2))
    (hn : B x ≠ 0) : mass (B x) % 2 = 1 := by
  rcases hx with h | h
  · exact (hn h).elim
  by_contra he
  obtain ⟨z,hz,lz⟩ := even_fill (B x) ⟨mass (B x) / 2, by omega⟩
  have hy : z-x ∈ piTwo presentation := by
    change B (z-x) = 0
    rw [map_sub,hz,sub_self]
  have ht := h _ hy
  rw [show x+(z-x) = z by abel] at ht
  change (mass z : ℝ) > 1/2 * mass (B x) at ht
  have hl : (2 : ℝ) * mass z ≤ mass (B x) := by exact_mod_cast lz
  linarith

lemma odd_in {x : Diagram} (ho : mass (B x) % 2 = 1) :
    x ∈ strictC presentation (1/2) := by
  intro y hy
  change B y = 0 at hy
  have h : mass (B (x+y)) ≤ 2 * mass (x+y) := twice _
  rw [map_add,hy,add_zero] at h
  have hl : (mass (B x) : ℝ) < 2 * mass (x+y) := by
    exact_mod_cast (show mass (B x) < 2 * mass (x+y) by omega)
  change (mass (x+y) : ℝ) > 1/2 * mass (B x)
  linarith

lemma parity (n : ℤ) : (n.natAbs : ℤ) % 2 = n % 2 := by omega

lemma parity_sum (c : Chain (Unit × Bool)) (h : mass c % 2 = 1) :
    (c (1,false) + c (1,true)) % 2 = 1 := by
  rw [coords] at h
  have ha := parity (c (1,false))
  have hb := parity (c (1,true))
  omega

lemma no_mix {x y : Diagram} (hx : x ∈ augmentedC presentation (1/2))
    (hy : y ∈ augmentedC presentation (1/2))
    (hs : x+y ∈ augmentedC presentation (1/2))
    (nx : B x ≠ 0) (ny : B y ≠ 0) : B (x+y) = 0 := by
  by_contra hn
  have ha := parity_sum _ (odd_mass hx nx)
  have hb := parity_sum _ (odd_mass hy ny)
  have hc := parity_sum _ (odd_mass hs hn)
  rw [map_add, Finsupp.add_apply, Finsupp.add_apply] at hc
  omega

def height (x : Diagram) := (B x (1,true)).natAbs

-- On the slice with first coordinate ±1, the second coordinate cannot grow.
lemma bound {S : Set Diagram} (hu : S ⊆ augmentedC presentation (1/2))
    {F : Finset Diagram} {x : Diagram} (h : Built S F x) :
    x ∈ S ∧ ((B x (1,false)).natAbs = 1 → height x ≤ F.sup height) := by
  induction h with
  | seed hf hs => exact ⟨hs,fun _ => Finset.le_sup hf⟩
  | @add x y _ _ hs ix iy =>
    refine ⟨hs,?_⟩
    by_cases nx : B x = 0
    · simpa only [height,map_add,nx,zero_add] using iy.2
    by_cases ny : B y = 0
    · simpa only [height,map_add,ny,add_zero] using ix.2
    rw [no_mix (hu ix.1) (hu iy.1) (hu hs) nx ny]
    simp
  | @act a x _ hs ih =>
    refine ⟨hs,?_⟩
    rw [scalar,map_zsmul,Finsupp.smul_apply,smul_eq_mul,Int.natAbs_mul]
    intro he
    have ha := Nat.eq_one_of_mul_eq_one_left he
    have hx := Nat.eq_one_of_mul_eq_one_right he
    rw [height,map_zsmul,Finsupp.smul_apply,smul_eq_mul,Int.natAbs_mul]
    rw [hx,one_mul]
    exact ih.2 ha

def cell (b : Bool) : Diagram := single (1, Sum.inl b) 1

lemma cell_bd (b : Bool) : B (cell b) = single (1,b) 1 := by
  rw [B,cell,bd_single]
  change path presentation 1 [(b,true)] = _
  simp [path,edge]

lemma impossible {S : Set Diagram} (hl : strictC presentation (1/2) ⊆ S)
    (hu : S ⊆ augmentedC presentation (1/2)) : ¬ generated S := by
  rintro ⟨F,_,gen⟩
  let n := F.sup height + 1
  let x := cell false + ((↑(2*n) : ℤ) • cell true)
  have ha : B x (1,false) = 1 := by
    simp [x, map_add,map_zsmul,cell_bd]
  have hb : height x = 2*n := by
    simp [height,x,map_add,map_zsmul,cell_bd,Int.natAbs_mul]
  have hx : x ∈ strictC presentation (1/2) := by
    apply odd_in
    rw [coords,ha]
    unfold height at hb
    rw [hb]
    simp
  have h := (bound hu (gen x (hl hx))).2 (by rw [ha]; rfl)
  unfold n at hb
  omega

end Pairs

open Pairs in
lemma negStrict : ¬ (∀ (G X R : Type) [Group G] [Finite X] [Finite R] (P : Pres G X R),
    Hyper P → ∀ k : ℝ, 0 < k → generated (strictC P k)) := by
  intro h
  exact impossible (Set.Subset.refl _) Set.subset_union_right
    (h Unit Bool Rel presentation hyper (1/2) (by norm_num))

open Pairs in
lemma negAug : ¬ (∀ (G X R : Type) [Group G] [Finite X] [Finite R] (P : Pres G X R),
    Hyper P → ∀ k : ℝ, 0 < k → generated (augmentedC P k)) := by
  intro h
  exact impossible Set.subset_union_right (Set.Subset.refl _)
    (h Unit Bool Rel presentation hyper (1/2) (by norm_num))

end
end OMA.S_mo_110331.Cayley

open OMA.S_mo_110331.Cayley in
theorem OMA.solution : type_of% @OMA.S_mo_110331.main := by
  refine ⟨negStrict,negAug,?_⟩
  intro G X R _ _ _ P H
  refine ⟨?_,stable P H⟩
  rintro ⟨n,hn⟩
  exact strict_ne P (n+1) (hn _ (by linarith))
