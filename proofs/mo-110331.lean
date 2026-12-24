import OMAStatements.S_mo_110331
import Mathlib

namespace OMA_H_S
open OMA.S_mo_110331 OMA.S_mo_110331.Cayley

section
variable {G X R : Type} [Group G] (P : Pres G X R)

noncomputable def tr (g : G) (c : Chain (G × R)) : Chain (G × R) := Finsupp.mapDomain (fun i => (g * i.1, i.2)) c

lemma mass_eq {I : Type} (c : Chain I) (s : Finset I) (h : c.support ⊆ s) :
    mass c = ∑ i ∈ s, (c i).natAbs :=
  Finsupp.sum_of_support_subset c h (fun _ n => n.natAbs) (fun _ _ => rfl)

lemma mass_add {I : Type} (c d : Chain I) : mass (c + d) ≤ mass c + mass d := by
  classical
  rw [mass_eq (c+d) (c.support ∪ d.support) Finsupp.support_add,
    mass_eq c _ Finset.subset_union_left, mass_eq d _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using Int.natAbs_add_le (c i) (d i)

lemma mass_neg {I : Type} (c : Chain I) : mass (-c) = mass c := by
  rw [mass_eq (-c) c.support (by rw [Finsupp.support_neg]), mass_eq c _ subset_rfl]
  simp

lemma mass_tr (g : G) (c : Chain (G × R)) : mass (tr g c) = mass c := by
  classical
  have hf : Function.Injective (fun i : G × R => (g * i.1, i.2)) := by
    intro a b h
    simp only [Prod.mk.injEq, mul_right_inj] at h
    exact Prod.ext h.1 h.2
  unfold tr
  rw [mass_eq _ (c.support.image (fun i : G × R => (g * i.1, i.2))) Finsupp.mapDomain_support,
    Finset.sum_image (fun a _ b _ h => hf h), mass_eq c _ subset_rfl]
  simp only [Finsupp.mapDomain_apply hf]

lemma finish_cons (g : G) (a : X × Bool) (w) : finish P g (a :: w) = finish P (step P g a) w := rfl

lemma finish_append (g : G) (u w) : finish P g (u ++ w) = finish P (finish P g u) w :=
  List.foldl_append

lemma finish_mul (g : G) (w : Word X) : ∀ h, finish P (g * h) w = g * finish P h w := by
  induction w with
  | nil => intro h; rfl
  | cons a w ih =>
    intro h
    have : step P (g*h) a = g * step P h a := by
      unfold step; split <;> rw [mul_assoc]
    rw [finish_cons, finish_cons, this, ih]

lemma finish_one (g : G) (w : Word X) : finish P g w = g * finish P 1 w := by
  rw [← finish_mul, mul_one]

lemma path_append (w : Word X) (u : Word X) : ∀ g, path P g (u ++ w) = path P g u + path P (finish P g u) w := by
  induction u with
  | nil => intro g; simp [path, finish]
  | cons a u ih =>
    intro g
    rw [List.cons_append, path, path, ih, finish_cons, add_assoc]

lemma boundary_single (g : G) (r : R) (n : ℤ) : boundary P (Finsupp.single (g,r) n) = n • path P g (P.rel r) := by
  simp [boundary]

lemma tr_add (g : G) (c d : Chain (G × R)) : tr g (c + d) = tr g c + tr g d := Finsupp.mapDomain_add

lemma tr_tr (g h : G) (c : Chain (G × R)) : tr g (tr h c) = tr (g*h) c := by
  unfold tr
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext i
  simp [mul_assoc]

lemma tr_one (c : Chain (G × R)) : tr 1 c = c := by
  unfold tr
  simp only [one_mul]
  exact Finsupp.mapDomain_id

lemma deriv_fill (hr : ∀ r, finish P 1 (P.rel r) = 1) {u v n} (d : Deriv P u v n) :
    ∃ c : Chain (G × R), mass c ≤ n ∧ ∀ g, finish P g u = finish P g v ∧
      path P g u - path P g v = boundary P (tr g c) := by
  induction d with
  | refl w =>
    exact ⟨0, by simp [mass], fun g => ⟨rfl, by simp [tr]⟩⟩
  | cancel x b =>
    refine ⟨0, by simp [mass], fun g => ?_⟩
    have h : step P (step P g (x,b)) (x,!b) = g := by
      cases b <;> simp [step, mul_assoc]
    refine ⟨h, ?_⟩
    have : edge P g (x,b) + edge P (step P g (x,b)) (x,!b) = 0 := by
      cases b
      · simp [edge]
      · simp only [Bool.not_true] at h
        simp only [edge, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]
        exact add_neg_cancel _
    simp [path, tr, this]
  | cell r =>
    refine ⟨Finsupp.single (1,r) 1, by simp [mass], fun g => ⟨?_, ?_⟩⟩
    · rw [finish_one, hr, mul_one]; rfl
    · simp [tr, boundary_single, path]
  | symm _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨-c, by rwa [mass_neg], fun g => ⟨(h g).1.symm, ?_⟩⟩
    have : tr g (-c) = -tr g c := (Finsupp.mapDomain.addMonoidHom _).map_neg c
    rw [this, map_neg, ← (h g).2, neg_sub]
  | trans _ _ ih1 ih2 =>
    obtain ⟨c, hc, h⟩ := ih1
    obtain ⟨c', hc', h'⟩ := ih2
    refine ⟨c + c', (mass_add _ _).trans (by omega), fun g => ⟨(h g).1.trans (h' g).1, ?_⟩⟩
    rw [tr_add, map_add, ← (h g).2, ← (h' g).2]
    abel
  | @cat u v w z n m _ _ ih1 ih2 =>
    obtain ⟨c, hc, h⟩ := ih1
    obtain ⟨c', hc', h'⟩ := ih2
    refine ⟨c + tr (finish P 1 u) c', (mass_add _ _).trans (by rw [mass_tr]; omega), fun g => ⟨?_, ?_⟩⟩
    · rw [finish_append, finish_append, (h g).1, (h' _).1]
    · rw [tr_add, map_add, ← (h g).2, tr_tr, ← finish_one, ← (h' _).2, path_append, path_append, ← (h g).1]
      abel

noncomputable def d1 : Chain (G × X) →+ Chain G :=
  Finsupp.liftAddHom (fun i => (smulAddHom ℤ _).flip (Finsupp.single (i.1 * P.gen i.2) 1 - Finsupp.single i.1 1))

lemma d1_single (g : G) (x : X) (n : ℤ) :
    d1 P (Finsupp.single (g,x) n) = n • (Finsupp.single (g * P.gen x) 1 - Finsupp.single g 1) := by
  simp [d1, smul_sub]

lemma d1_edge (g : G) (a : X × Bool) : d1 P (edge P g a) = Finsupp.single (step P g a) 1 - Finsupp.single g 1 := by
  obtain ⟨x, b⟩ := a
  cases b <;> simp [edge, step, d1_single]

lemma d1_path (w : Word X) : ∀ g, d1 P (path P g w) = Finsupp.single (finish P g w) 1 - Finsupp.single g 1 := by
  induction w with
  | nil => intro g; simp [path, finish]
  | cons a w ih =>
    intro g
    rw [path, map_add, d1_edge, ih, finish_cons]
    abel

lemma d1_boundary (hr : ∀ r, finish P 1 (P.rel r) = 1) (c : Chain (G × R)) : d1 P (boundary P c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single i n =>
    obtain ⟨g, r⟩ := i
    rw [boundary_single, map_zsmul, d1_path, finish_one, hr, mul_one, sub_self, smul_zero]

lemma d1_apply [Fintype X] (z : Chain (G × X)) (v : G) :
    d1 P z v = ∑ x, (z (v * (P.gen x)⁻¹, x) - z (v, x)) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Finsupp.add_apply, ha, hb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finsupp.add_apply]
    ring
  | single i n =>
    obtain ⟨g, y⟩ := i
    rw [d1_single, Finset.sum_sub_distrib]
    have h1 : ∑ x, (Finsupp.single (g,y) n) (v * (P.gen x)⁻¹, x) = if g * P.gen y = v then n else 0 := by
      rw [Finset.sum_eq_single y]
      · simp only [Finsupp.single_apply, Prod.mk.injEq, and_true, eq_mul_inv_iff_mul_eq]
      · intro x _ hx
        rw [Finsupp.single_apply, if_neg]
        simp only [Prod.mk.injEq, not_and]
        exact fun _ h => hx h.symm
      · simp
    have h2 : ∑ x, (Finsupp.single (g,y) n) (v, x) = if g = v then n else 0 := by
      rw [Finset.sum_eq_single y]
      · simp only [Finsupp.single_apply, Prod.mk.injEq, and_true]
      · intro x _ hx
        rw [Finsupp.single_apply, if_neg]
        simp only [Prod.mk.injEq, not_and]
        exact fun _ h => hx h.symm
      · simp
    rw [h1, h2]
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero]

def de (d : G × (X × Bool)) : G × X := if d.2.2 then (d.1, d.2.1) else (step P d.1 d.2, d.2.1)

def Av (z : Chain (G × X)) (d : G × (X × Bool)) : Prop :=
  if d.2.2 then 0 < z (de P d) else z (de P d) < 0

lemma edge_de (d : G × (X × Bool)) : edge P d.1 d.2 = Finsupp.single (de P d) (if d.2.2 then 1 else -1) := by
  obtain ⟨g, x, b⟩ := d
  cases b <;> simp [edge, de, Finsupp.single_neg]

lemma av_inj (z : Chain (G × X)) (d d' : G × (X × Bool)) (h : Av P z d) (h' : Av P z d')
    (e : de P d = de P d') : d = d' := by
  unfold Av at h h'
  rw [← e] at h'
  obtain ⟨g, x, b⟩ := d
  obtain ⟨g', x', b'⟩ := d'
  cases b <;> cases b' <;> simp [de, step] at h h' e ⊢
  · obtain ⟨e1, e2⟩ := e
    subst e2
    exact ⟨mul_right_cancel e1, rfl⟩
  · omega
  · omega
  · exact e

lemma mass_sub_list (L : List (G × (X × Bool))) : ∀ z : Chain (G × X), (∀ d ∈ L, Av P z d) →
    (L.map (de P)).Nodup → mass (z - (L.map (fun d => edge P d.1 d.2)).sum) + L.length = mass z := by
  induction L with
  | nil => intro z _ _; simp
  | cons d L ih =>
    intro z h hn
    classical
    rw [List.map_cons, List.nodup_cons] at hn
    have hd := h d (by simp)
    set z' := z - edge P d.1 d.2 with hz'
    have hne : ∀ e, e ≠ de P d → z' e = z e := by
      intro e he
      rw [hz', edge_de, Finsupp.sub_apply, Finsupp.single_eq_of_ne he, sub_zero]
    have h1 : mass z' + 1 = mass z := by
      have hmem : de P d ∈ z.support := by
        rw [Finsupp.mem_support_iff]
        unfold Av at hd
        split at hd <;> omega
      have hsub : z'.support ⊆ z.support := by
        intro e he
        by_cases h0 : e = de P d
        · rw [h0]; exact hmem
        · rw [Finsupp.mem_support_iff, hne e h0] at he
          exact Finsupp.mem_support_iff.2 he
      rw [mass_eq z' _ hsub, mass_eq z _ subset_rfl, ← Finset.sum_erase_add _ _ hmem,
        ← Finset.sum_erase_add _ _ hmem]
      have hA : ∑ e ∈ z.support.erase (de P d), (z' e).natAbs = ∑ e ∈ z.support.erase (de P d), (z e).natAbs :=
        Finset.sum_congr rfl fun e he => by rw [hne e (Finset.ne_of_mem_erase he)]
      have hB : (z' (de P d)).natAbs + 1 = (z (de P d)).natAbs := by
        rw [hz', edge_de, Finsupp.sub_apply, Finsupp.single_eq_same]
        unfold Av at hd
        split at hd <;> rename_i hb
        · rw [if_pos hb]; omega
        · rw [if_neg hb]; omega
      omega
    have h2 := ih z' (by
      intro e he
      have hee : de P e ≠ de P d := fun c => hn.1 (c ▸ List.mem_map_of_mem he)
      have := h e (by simp [he])
      unfold Av at this ⊢
      rwa [hne _ hee]) hn.2
    have : z - (((d :: L).map (fun d => edge P d.1 d.2)).sum) = z' - (L.map (fun d => edge P d.1 d.2)).sum := by
      rw [List.map_cons, List.sum_cons, hz', sub_add_eq_sub_sub]
    rw [this, List.length_cons]
    omega

lemma find_loop [Fintype X] (z : Chain (G × X)) (hz : d1 P z = 0) (h0 : z ≠ 0) :
    ∃ g w, finish P g w = g ∧ 0 < w.length ∧ mass (z - path P g w) + w.length = mass z := by
  classical
  have next : ∀ d : {d // Av P z d}, ∃ d' : {d // Av P z d}, d'.1.1 = step P d.1.1 d.1.2 := by
    rintro ⟨⟨g, x, b⟩, hd⟩
    by_contra hc
    set v := step P g (x,b) with hv
    have hA : ∀ y, z (v,y) ≤ 0 := by
      intro y
      by_contra hy
      exact hc ⟨⟨(v, y, true), by simp [Av, de]; omega⟩, rfl⟩
    have hB : ∀ y, 0 ≤ z (v * (P.gen y)⁻¹, y) := by
      intro y
      by_contra hy
      exact hc ⟨⟨(v, y, false), by simp [Av, de, step]; omega⟩, rfl⟩
    have hs : ∑ y, (z (v * (P.gen y)⁻¹, y) - z (v, y)) = 0 := by
      rw [← d1_apply P, hz]; rfl
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by have := hA y; have := hB y; omega)).1 hs x (Finset.mem_univ _)
    have h1 := hA x
    have h2 := hB x
    unfold Av at hd
    cases b
    · simp [de] at hd
      rw [← hv] at hd
      omega
    · simp [de] at hd
      have e : v * (P.gen x)⁻¹ = g := by simp [hv, step]
      rw [← e] at hd
      omega
  choose nx hnx using next
  have start : ∃ d, Av P z d := by
    obtain ⟨⟨g, x⟩, h⟩ := Finsupp.ne_iff.1 h0
    rw [Finsupp.zero_apply] at h
    rcases lt_or_gt_of_ne h with h | h
    · refine ⟨(g * P.gen x, x, false), ?_⟩
      simpa [Av, de, step] using h
    · exact ⟨(g, x, true), by simpa [Av, de] using h⟩
  obtain ⟨d0, hd0⟩ := start
  let f : ℕ → {d // Av P z d} := fun n => nx^[n] ⟨d0, hd0⟩
  have hf : ∀ n, (f (n+1)).1.1 = step P (f n).1.1 (f n).1.2 := by
    intro n
    simp only [f, Function.iterate_succ_apply']
    exact hnx _
  have rep : ∃ j, ∃ i < j, (f j).1.1 = (f i).1.1 := by
    by_contra hc
    have inj : Function.Injective (fun n => de P (f n).1) := by
      intro a b hab
      have e := av_inj P z _ _ (f a).2 (f b).2 hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd ⟨b, a, h, by rw [e]⟩ hc
      · exact h
      · exact absurd ⟨a, b, h, by rw [e]⟩ hc
    have : Set.range (fun n => de P (f n).1) ⊆ (z.support : Set _) := by
      rintro _ ⟨n, rfl⟩
      change de P (f n).1 ∈ (z.support : Set _)
      have := (f n).2
      unfold Av at this
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      split at this <;> omega
    exact (Set.infinite_range_of_injective inj) (z.support.finite_toSet.subset this)
  obtain ⟨i, hij, he⟩ := Nat.find_spec rep
  set j := Nat.find rep with hj
  have walk : ∀ n i, finish P (f i).1.1 ((List.range' i n).map (fun k => (f k).1.2)) = (f (i+n)).1.1 ∧
      path P (f i).1.1 ((List.range' i n).map (fun k => (f k).1.2)) =
        (((List.range' i n).map (fun k => (f k).1)).map (fun d => edge P d.1 d.2)).sum := by
    intro n
    induction n with
    | zero => intro i; simp [finish, path]
    | succ n ih =>
      intro i
      simp only [List.range'_succ, List.map_cons, List.sum_cons, finish_cons, path, ← hf]
      refine ⟨?_, by rw [(ih (i+1)).2]⟩
      rw [(ih (i+1)).1, Nat.add_right_comm, Nat.add_assoc]
  refine ⟨(f i).1.1, (List.range' i (j-i)).map (fun k => (f k).1.2), ?_, ?_, ?_⟩
  · rw [(walk _ _).1, Nat.add_sub_cancel' hij.le, he]
  · simp; omega
  · rw [(walk _ _).2]
    have := mass_sub_list P ((List.range' i (j-i)).map (fun k => (f k).1)) z (by
      intro d hd
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hd
      exact (f k).2) (by
      rw [List.map_map]
      refine List.Nodup.map_on ?_ List.nodup_range'
      intro a ha b hb hab
      rw [List.mem_range'_1] at ha hb
      have e := av_inj P z _ _ (f a).2 (f b).2 hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd ⟨a, h, by rw [e]⟩ (Nat.find_min rep (show b < j by omega))
      · exact h
      · exact absurd ⟨b, h, by rw [e]⟩ (Nat.find_min rep (show a < j by omega)))
    simpa using this

lemma fill [Finite X] (H : Hyper P) : ∃ K : ℕ, ∀ z : Chain (G × X), d1 P z = 0 →
    ∃ c : Chain (G × R), boundary P c = z ∧ mass c ≤ K * mass z := by
  obtain ⟨_, hr, K, hK⟩ := H
  have := Fintype.ofFinite X
  refine ⟨K, fun z => ?_⟩
  induction hm : mass z using Nat.strong_induction_on generalizing z with
  | _ m ih =>
    intro hz
    by_cases h0 : z = 0
    · exact ⟨0, by simp [h0], by simp [mass]⟩
    obtain ⟨g, w, hw, hlen, hmass⟩ := find_loop P z hz h0
    have hw1 : finish P 1 w = 1 := by
      rw [finish_one] at hw
      exact mul_left_cancel (hw.trans (mul_one g).symm)
    obtain ⟨n, hd, hn⟩ := hK w hw1
    obtain ⟨c, hc, h⟩ := deriv_fill P hr hd
    have hb : boundary P (tr g c) = path P g w := by
      rw [← (h g).2]; simp [path]
    obtain ⟨c', hc', hm'⟩ := ih _ (by omega) (z - path P g w) rfl (by
      rw [map_sub, hz, d1_path, hw, sub_self, sub_zero])
    refine ⟨tr g c + c', by rw [map_add, hb, hc']; abel, ?_⟩
    refine (mass_add _ _).trans ?_
    rw [mass_tr, ← hm, ← hmass, mul_add]
    have := hc.trans hn
    omega

end

def P0 : Pres PUnit Bool (Fin 3) where
  gen := fun _ => 1
  rel := ![[(false,true),(false,true)], [(false,true),(false,true),(false,true)], [(true,true)]]

abbrev C0 := Chain (PUnit × Fin 3)
def s (c : C0) : ℤ := 2 * c (1,0) + 3 * c (1,1)

lemma bd (c : C0) : boundary P0 c = Finsupp.single (1,false) (s c) + Finsupp.single (1,true) (c (1,2)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [s]
  | add a b ha hb =>
    rw [map_add, ha, hb]
    have : s (a+b) = s a + s b := by simp [s]; ring
    rw [this, Finsupp.add_apply, Finsupp.single_add, Finsupp.single_add]
    abel
  | single i n =>
    obtain ⟨g, r⟩ := i
    obtain rfl : g = 1 := Subsingleton.elim _ _
    have he : ∀ g x, edge P0 g (x,true) = Finsupp.single (1,x) 1 := by
      intro g x
      show Finsupp.single (g,x) 1 = _
      rw [Subsingleton.elim g 1]
    have h0 : path P0 1 (P0.rel 0) = Finsupp.single (1,false) 2 := by
      show path P0 1 [(false,true),(false,true)] = _
      simp only [path, he, add_zero]
      rw [← Finsupp.single_add]; rfl
    have h1 : path P0 1 (P0.rel 1) = Finsupp.single (1,false) 3 := by
      show path P0 1 [(false,true),(false,true),(false,true)] = _
      simp only [path, he, add_zero]
      rw [← Finsupp.single_add, ← Finsupp.single_add]; rfl
    have h2 : path P0 1 (P0.rel 2) = Finsupp.single (1,true) 1 := by
      show path P0 1 [(true,true)] = _
      simp only [path, he, add_zero]
    rw [boundary_single]
    fin_cases r
    · show n • path P0 1 (P0.rel 0) = _
      rw [h0, Finsupp.smul_single]; simp [s, Finsupp.single_apply, mul_comm]
    · show n • path P0 1 (P0.rel 1) = _
      rw [h1, Finsupp.smul_single]; simp [s, Finsupp.single_apply, mul_comm]
    · show n • path P0 1 (P0.rel 2) = _
      rw [h2, Finsupp.smul_single]; simp [s, Finsupp.single_apply]

lemma mass0 (c : C0) : mass c = (c (1,0)).natAbs + (c (1,1)).natAbs + (c (1,2)).natAbs := by
  rw [mass_eq c Finset.univ (Finset.subset_univ _), Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_three]

lemma massb (c : C0) : mass (boundary P0 c) = (s c).natAbs + (c (1,2)).natAbs := by
  rw [bd, mass_eq _ Finset.univ (Finset.subset_univ _), Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
  simp [Subsingleton.elim (default : PUnit.{1}) 1, add_comm]

lemma pi0 (c : C0) : c ∈ piTwo P0 ↔ s c = 0 ∧ c (1,2) = 0 := by
  show boundary P0 c = 0 ↔ _
  constructor
  · intro h
    have := massb c
    have e : mass (boundary P0 c) = 0 := by rw [h]; simp [mass]
    rw [e] at this
    exact ⟨Int.natAbs_eq_zero.1 (by omega), Int.natAbs_eq_zero.1 (by omega)⟩
  · rintro ⟨h1, h2⟩
    rw [bd, h1, h2]; simp

noncomputable def mk (a b c : ℤ) : C0 := Finsupp.single (1,0) a + Finsupp.single (1,1) b + Finsupp.single (1,2) c

lemma mk0 (a b c) : mk a b c (1,0) = a := by simp [mk, Finsupp.single_apply]
lemma mk1 (a b c) : mk a b c (1,1) = b := by simp [mk, Finsupp.single_apply]
lemma mk2 (a b c) : mk a b c (1,2) = c := by simp [mk, Finsupp.single_apply]

lemma strict_iff (c : C0) : c ∈ strictC P0 1 ↔ (s c).natAbs = 1 := by
  show (∀ y ∈ piTwo P0, (mass (c+y) : ℝ) > 1 * mass (boundary P0 c)) ↔ _
  simp only [one_mul, gt_iff_lt, Nat.cast_lt]
  constructor
  · intro h
    by_contra hs
    set t := -((c (1,0) + 1) / 3) with ht
    have := h (mk (3*t) (-2*t) 0) (by
      rw [pi0]; simp only [s, mk0, mk1, mk2, and_true]; ring)
    rw [massb, mass0] at this
    simp only [Finsupp.add_apply, mk0, mk1, mk2, add_zero] at this
    unfold s at this hs
    omega
  · intro hs y hy
    rw [pi0] at hy
    rw [massb, mass0]
    simp only [Finsupp.add_apply, hy.2, add_zero]
    have h1 := hy.1
    unfold s at h1 hs ⊢
    omega

lemma notgen (T : Set C0) (h1 : ∀ x ∈ T, (s x).natAbs = 1 ∨ (s x = 0 ∧ x (1,2) = 0))
    (h2 : ∀ x : C0, (s x).natAbs = 1 → x ∈ T) : ¬ generated T := by
  rintro ⟨F, hF, hb⟩
  set B := ∑ f ∈ F, (f (1,2)).natAbs with hB
  have key : ∀ x, Built T F x → x ∈ T ∧ (x (1,2)).natAbs ≤ B := by
    intro x hx
    induction hx with
    | seed hf hT => exact ⟨hT, Finset.single_le_sum (f := fun f : C0 => (f (1,2)).natAbs) (fun _ _ => Nat.zero_le _) hf⟩
    | @add x y _ _ hxy ihx ihy =>
      refine ⟨hxy, ?_⟩
      have es : s (x+y) = s x + s y := by simp [s]; ring
      have e2 : (x+y) (1,2) = x (1,2) + y (1,2) := Finsupp.add_apply _ _ _
      rcases h1 _ hxy with h | h
      · rcases h1 _ ihx.1 with hx | hx <;> rcases h1 _ ihy.1 with hy | hy
        · omega
        · rw [e2, hy.2, add_zero]; exact ihx.2
        · rw [e2, hx.2, zero_add]; exact ihy.2
        · omega
      · rw [h.2]; simp
    | @act a x _ hax ih =>
      refine ⟨hax, ?_⟩
      have e : ringAct a x = (a.sum fun _ n => n) • x := by
        unfold ringAct
        have : ∀ g : PUnit, Finsupp.mapDomain (fun i : PUnit × Fin 3 => (g*i.1,i.2)) x = x := by
          intro g
          have : (fun i : PUnit × Fin 3 => (g*i.1,i.2)) = id := by
            funext i
            exact Prod.ext (Subsingleton.elim _ _) rfl
          rw [this, Finsupp.mapDomain_id]
        simp only [this, Finsupp.sum, Finset.sum_smul]
      rw [e] at hax ⊢
      set m := a.sum fun _ n => n
      have es : s (m • x) = m * s x := by simp [s]; ring
      have e2 : (m • x) (1,2) = m * x (1,2) := by simp
      rcases h1 _ hax with h | h
      · rw [es, Int.natAbs_mul] at h
        have := Nat.eq_one_of_mul_eq_one_right h
        rw [e2, Int.natAbs_mul, this, one_mul]; exact ih.2
      · rw [h.2]; simp
  have hx : mk (-1) 1 (B+1) ∈ T := h2 _ (by unfold s; rw [show ((PUnit.unit:PUnit.{1}),(0:Fin 3)) = (1,0) from rfl, show ((PUnit.unit:PUnit.{1}),(1:Fin 3)) = (1,1) from rfl, mk0, mk1]; rfl)
  have := (key _ (hb _ hx)).2
  rw [mk2] at this
  omega

lemma hyp0 : Hyper P0 := by
  refine ⟨fun g => ⟨[], Subsingleton.elim _ _⟩, fun r => Subsingleton.elim _ _, 2, fun w _ => ?_⟩
  have pos : ∀ x : Bool, ∃ n ≤ 2, Deriv P0 [(x,true)] [] n := by
    intro x
    cases x
    · have a : Deriv P0 [(false,true),(false,true)] [] 1 := Deriv.cell (P := P0) 0
      have b : Deriv P0 [(false,true),(false,true),(false,true)] [] 1 := Deriv.cell (P := P0) 1
      have c : Deriv P0 [(false,true),(false,true),(false,true)] [(false,true)] (0+1) :=
        Deriv.cat (Deriv.refl [(false,true)]) a
      exact ⟨_, le_rfl, Deriv.trans (Deriv.symm c) b⟩
    · exact ⟨1, by omega, Deriv.cell (P := P0) 2⟩
  have one : ∀ a : Bool × Bool, ∃ n ≤ 2, Deriv P0 [a] [] n := by
    rintro ⟨x, b⟩
    obtain ⟨n, hn, d⟩ := pos x
    cases b
    · have c : Deriv P0 [(x,false),(x,true)] [(x,false)] (0+n) :=
        Deriv.cat (Deriv.refl [(x,false)]) d
      refine ⟨_, ?_, Deriv.trans (Deriv.symm c) (Deriv.cancel x false)⟩
      omega
    · exact ⟨n, hn, d⟩
  induction w with
  | nil => exact ⟨0, Deriv.refl _, by simp⟩
  | cons a w ih =>
    obtain ⟨n, d, hn⟩ := ih (Subsingleton.elim _ _)
    obtain ⟨m, hm, e⟩ := one a
    refine ⟨m+n, Deriv.cat e d, ?_⟩
    rw [List.length_cons]; omega

end OMA_H_S

open OMA.S_mo_110331 OMA.S_mo_110331.Cayley OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_110331.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    refine notgen (strictC P0 1) (fun x hx => Or.inl ((strict_iff x).1 hx)) (fun x hx => (strict_iff x).2 hx) ?_
    exact h PUnit Bool (Fin 3) P0 hyp0 1 one_pos
  · intro h
    refine notgen (augmentedC P0 1) (fun x hx => ?_) (fun x hx => Or.inr ((strict_iff x).2 hx)) ?_
    · rcases hx with hx | hx
      · exact Or.inr ((pi0 x).1 hx)
      · exact Or.inl ((strict_iff x).1 hx)
    · exact h PUnit Bool (Fin 3) P0 hyp0 1 one_pos
  · intro G X R _ _ _ P H
    have zero_pi : (0 : Chain (G × R)) ∈ piTwo P := map_zero (boundary P)
    constructor
    · rintro ⟨n, hn⟩
      have e := hn (max n 0 + 1) (by have := le_max_left n 0; linarith)
      rw [← e] at zero_pi
      have := zero_pi 0 (map_zero (boundary P))
      simp [mass] at this
    · obtain ⟨K, hK⟩ := fill P H
      refine ⟨K, fun k hk => ?_⟩
      apply Set.Subset.antisymm
      · rintro c (hc | hc)
        · exact hc
        exfalso
        obtain ⟨c', hc', hm⟩ := hK (boundary P c) (d1_boundary P H.2.1 c)
        have := hc (c' - c) (show boundary P (c' - c) = 0 by rw [map_sub, hc', sub_self])
        rw [add_sub_cancel] at this
        have h1 : (mass c' : ℝ) ≤ K * mass (boundary P c) := by exact_mod_cast hm
        have h2 : (K:ℝ) * mass (boundary P c) ≤ k * mass (boundary P c) :=
          mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _)
        linarith
      · exact Set.subset_union_left
