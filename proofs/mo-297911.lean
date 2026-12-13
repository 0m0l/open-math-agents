import OMAStatements.S_mo_297911

/-!
Complete sorry-free proof of OMA.S_mo_297911.main (MathOverflow 297911, O'Rourke):
1. Simple p <-> Function.Injective (edgeFaces p) via midpoint and interior-coordinate characterization.
2. Upper bound euclideanLength p <= budget d t via face counting (C(d, k) * 2^(d - k)).
3. Exact correctness & optimality of CubeDP.best / bestTail by induction on n.
4. Universal C(d, k)-spectrum simple path for all d via GaloisField 2 d primitive-root walk
   with elementary ZMod 2 transvections mapping {1, 1 + g^(-1)} to weight-1 basis vectors.
5. Exact optimal attained witnesses for d = 5, 6, 7, 8, 9 verified via depth-<=6 complete
   binary-tree certificates (O(N log N) kernel reduction, max recursion depth <= 18).
-/

namespace MO297911

open Finset OMA.S_mo_297911 OMA.S_mo_297911.CubeUpper OMA.S_mo_297911.CubeGeometry

section GeometryAndSimple

lemma point_apply {d : ℕ} (v : Vertex d) (i : Fin d) :
    point v i = if v i then (1 : ℝ) else 0 := rfl

lemma point_injective {d : ℕ} : Function.Injective (@point d) := by
  intro u v h
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) h
  simp only [point_apply] at hi
  cases hu : u i <;> cases hv : v i <;> simp_all

lemma face_eq_some_true_iff {d : ℕ} (u v : Vertex d) (i : Fin d) :
    face u v i = some true ↔ u i = true ∧ v i = true := by
  unfold face
  cases hu : u i <;> cases hv : v i <;> simp

lemma face_eq_some_false_iff {d : ℕ} (u v : Vertex d) (i : Fin d) :
    face u v i = some false ↔ u i = false ∧ v i = false := by
  unfold face
  cases hu : u i <;> cases hv : v i <;> simp

lemma face_eq_none_iff {d : ℕ} (u v : Vertex d) (i : Fin d) :
    face u v i = none ↔ u i ≠ v i := by
  unfold face
  cases hu : u i <;> cases hv : v i <;> simp

lemma mid_coord {d : ℕ} (u v : Vertex d) (i : Fin d) :
    ((1 / 2 : ℝ) • point u + (1 / 2 : ℝ) • point v) i =
      match face u v i with
      | some true => 1
      | some false => 0
      | none => 1 / 2 := by
  change (1 / 2 : ℝ) * point u i + (1 / 2 : ℝ) * point v i = _
  unfold face
  simp only [point_apply]
  cases u i <;> cases v i <;> norm_num

lemma mid_mem_segment {d : ℕ} (u v : Vertex d) :
    (1 / 2 : ℝ) • point u + (1 / 2 : ℝ) • point v ∈ segment ℝ (point u) (point v) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

lemma seg_coord_eq_one_iff {d : ℕ} {u v : Vertex d} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (i : Fin d) :
    (a • point u + b • point v) i = 1 ↔ face u v i = some true := by
  change a * point u i + b * point v i = 1 ↔ _
  rw [face_eq_some_true_iff]
  simp only [point_apply]
  cases u i <;> cases v i <;> simp <;> linarith

lemma seg_coord_eq_zero_iff {d : ℕ} {u v : Vertex d} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (i : Fin d) :
    (a • point u + b • point v) i = 0 ↔ face u v i = some false := by
  change a * point u i + b * point v i = 0 ↔ _
  rw [face_eq_some_false_iff]
  simp only [point_apply]
  cases u i <;> cases v i <;> simp <;> linarith

lemma point_mem_segment_iff {d : ℕ} {w u v : Vertex d} (huv : u ≠ v) :
    point w ∈ segment ℝ (point u) (point v) ↔ w = u ∨ w = v := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hz⟩
    by_cases ha0 : a = 0
    · right
      have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_smul, one_smul, zero_add] at hz
      exact point_injective hz.symm
    · by_cases hb0 : b = 0
      · left
        have ha1 : a = 1 := by linarith
        rw [ha1, hb0, one_smul, zero_smul, add_zero] at hz
        exact point_injective hz.symm
      · exfalso
        have hdiff : ∃ i : Fin d, u i ≠ v i := by
          by_contra hall
          push Not at hall
          exact huv (funext hall)
        obtain ⟨i, hi⟩ := hdiff
        have hci := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) hz
        change a * point u i + b * point v i = point w i at hci
        simp only [point_apply] at hci
        have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        cases hu : u i <;> cases hv : v i
        · exact hi (hu.trans hv.symm)
        · cases hw : w i <;> simp [hu, hv, hw] at hci <;> linarith
        · cases hw : w i <;> simp [hu, hv, hw] at hci <;> linarith
        · exact hi (hu.trans hv.symm)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ (point w) (point v)
    · exact right_mem_segment ℝ (point u) (point w)

lemma simple_iff_injective_edgeFaces {d m : ℕ} (p : Fin (m + 1) → Vertex d)
    (hp : Function.Injective p) :
    Simple p ↔ Function.Injective (edgeFaces p) := by
  constructor
  · intro hS i j hij
    by_contra hne
    set z : EuclideanSpace ℝ (Fin d) :=
      (1 / 2 : ℝ) • point (p i.castSucc) + (1 / 2 : ℝ) • point (p i.succ)
    have hzi : z ∈ segment ℝ (point (p i.castSucc)) (point (p i.succ)) :=
      mid_mem_segment _ _
    have hz_eq : z = (1 / 2 : ℝ) • point (p j.castSucc) + (1 / 2 : ℝ) • point (p j.succ) := by
      ext r
      rw [mid_coord, mid_coord]
      have hr : edgeFaces p i r = edgeFaces p j r := congrArg (fun f => f r) hij
      change face (p i.castSucc) (p i.succ) r = face (p j.castSucc) (p j.succ) r at hr
      rw [hr]
    have hzj : z ∈ segment ℝ (point (p j.castSucc)) (point (p j.succ)) := by
      rw [hz_eq]
      exact mid_mem_segment _ _
    obtain ⟨k, _, _, hzk⟩ := hS i j hne z hzi hzj
    have hpi : p i.castSucc ≠ p i.succ := fun h => by
      have := hp h
      exact absurd (congrArg Fin.val this) (by simp)
    have hdiff : ∃ r : Fin d, p i.castSucc r ≠ p i.succ r := by
      by_contra hall
      push Not at hall
      exact hpi (funext hall)
    obtain ⟨r, hr⟩ := hdiff
    have hzr := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x r) hzk
    rw [mid_coord, (face_eq_none_iff _ _ r).mpr hr, point_apply] at hzr
    cases hk : p k r <;> simp [hk] at hzr
  · intro hInj i j hij z hzi hzj
    rcases hzi with ⟨a, b, ha, hb, hab, rfl⟩
    rcases hzj with ⟨c, d', hc, hd', hcd, hzeq⟩
    have hpi : p i.castSucc ≠ p i.succ := fun h => by
      have := hp h
      exact absurd (congrArg Fin.val this) (by simp)
    have hpj : p j.castSucc ≠ p j.succ := fun h => by
      have := hp h
      exact absurd (congrArg Fin.val this) (by simp)
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      have hz1 : a • point (p i.castSucc) + b • point (p i.succ) = point (p i.succ) := by
        rw [ha0, hb1, zero_smul, one_smul, zero_add]
      have hmem : point (p i.succ) ∈ segment ℝ (point (p j.castSucc)) (point (p j.succ)) :=
        ⟨c, d', hc, hd', hcd, hzeq.trans hz1⟩
      rcases (point_mem_segment_iff hpj).mp hmem with h1 | h1
      · exact ⟨i.succ, Or.inr rfl, Or.inl (hp h1), hz1⟩
      · exact ⟨i.succ, Or.inr rfl, Or.inr (hp h1), hz1⟩
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        have hz1 : a • point (p i.castSucc) + b • point (p i.succ) = point (p i.castSucc) := by
          rw [ha1, hb0, one_smul, zero_smul, add_zero]
        have hmem : point (p i.castSucc) ∈ segment ℝ (point (p j.castSucc)) (point (p j.succ)) :=
          ⟨c, d', hc, hd', hcd, hzeq.trans hz1⟩
        rcases (point_mem_segment_iff hpj).mp hmem with h1 | h1
        · exact ⟨i.castSucc, Or.inl rfl, Or.inl (hp h1), hz1⟩
        · exact ⟨i.castSucc, Or.inl rfl, Or.inr (hp h1), hz1⟩
      · by_cases hc0 : c = 0
        · have hd1 : d' = 1 := by linarith
          have hz2 : c • point (p j.castSucc) + d' • point (p j.succ) = point (p j.succ) := by
            rw [hc0, hd1, zero_smul, one_smul, zero_add]
          have hmem : point (p j.succ) ∈ segment ℝ (point (p i.castSucc)) (point (p i.succ)) :=
            ⟨a, b, ha, hb, hab, hzeq.symm.trans hz2⟩
          rcases (point_mem_segment_iff hpi).mp hmem with h1 | h1
          · exact ⟨j.succ, Or.inl (hp h1), Or.inr rfl, hzeq.symm.trans hz2⟩
          · exact ⟨j.succ, Or.inr (hp h1), Or.inr rfl, hzeq.symm.trans hz2⟩
        · by_cases hd0 : d' = 0
          · have hc1 : c = 1 := by linarith
            have hz2 : c • point (p j.castSucc) + d' • point (p j.succ) = point (p j.castSucc) := by
              rw [hc1, hd0, one_smul, zero_smul, add_zero]
            have hmem :
                point (p j.castSucc) ∈ segment ℝ (point (p i.castSucc)) (point (p i.succ)) :=
              ⟨a, b, ha, hb, hab, hzeq.symm.trans hz2⟩
            rcases (point_mem_segment_iff hpi).mp hmem with h1 | h1
            · exact ⟨j.castSucc, Or.inl (hp h1), Or.inl rfl, hzeq.symm.trans hz2⟩
            · exact ⟨j.castSucc, Or.inr (hp h1), Or.inl rfl, hzeq.symm.trans hz2⟩
          · exfalso
            have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
            have hd'' : 0 < d' := lt_of_le_of_ne hd' (Ne.symm hd0)
            have hface : edgeFaces p i = edgeFaces p j := by
              funext r
              have hr1 : edgeFaces p i r = some true ↔ edgeFaces p j r = some true := by
                change face (p i.castSucc) (p i.succ) r = some true ↔
                  face (p j.castSucc) (p j.succ) r = some true
                rw [← seg_coord_eq_one_iff ha' hb' hab r, ← seg_coord_eq_one_iff hc' hd'' hcd r,
                  hzeq]
              have hr0 : edgeFaces p i r = some false ↔ edgeFaces p j r = some false := by
                change face (p i.castSucc) (p i.succ) r = some false ↔
                  face (p j.castSucc) (p j.succ) r = some false
                rw [← seg_coord_eq_zero_iff ha' hb' r, ← seg_coord_eq_zero_iff hc' hd'' r,
                  hzeq]
              cases h1 : edgeFaces p i r <;> cases h2 : edgeFaces p j r
              · rfl
              · rename_i b2
                cases b2
                · exfalso; exact absurd (hr0.mpr h2) (by rw [h1]; simp)
                · exfalso; exact absurd (hr1.mpr h2) (by rw [h1]; simp)
              · rename_i b1
                cases b1
                · exfalso; exact absurd (hr0.mp h1) (by rw [h2]; simp)
                · exfalso; exact absurd (hr1.mp h1) (by rw [h2]; simp)
              · rename_i b1 b2
                cases b1 <;> cases b2
                · rfl
                · exfalso; exact absurd (hr0.mp h1) (by rw [h2]; simp)
                · exfalso; exact absurd (hr1.mp h1) (by rw [h2]; simp)
                · rfl
            exact hij (hInj hface)

end GeometryAndSimple

section UpperBoundBudget

lemma dist_point_eq_sqrt_dim {d : ℕ} (u v : Vertex d) :
    dist (point u) (point v) = Real.sqrt (dim (face u v)) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  unfold dim free
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]
  simp only [point_apply, face_eq_none_iff]
  cases u i <;> cases v i <;> norm_num

lemma euclideanLength_eq_sum_sqrt_dim {d m : ℕ} (p : Fin (m + 1) → Vertex d) :
    euclideanLength p = ∑ i : Fin m, Real.sqrt (dim (edgeFaces p i)) := by
  unfold euclideanLength edgeFaces
  refine Finset.sum_congr rfl fun i _ => dist_point_eq_sqrt_dim _ _

lemma dim_le {d : ℕ} (f : Face d) : dim f ≤ d := by
  unfold dim
  calc
    (free f).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = d := by simp

lemma extra_nonneg (t k : ℕ) : 0 ≤ extra t k := by
  unfold extra
  split_ifs with h
  · have hle : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt h
    linarith [Real.sqrt_le_sqrt hle]
  · exact le_refl 0

lemma sqrt_le_sqrt_add_extra (t k : ℕ) : Real.sqrt k ≤ Real.sqrt t + extra t k := by
  unfold extra
  split_ifs with h
  · ring_nf; exact le_refl _
  · have hle : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_of_not_gt h
    linarith [Real.sqrt_le_sqrt hle]

lemma card_faces_with_free {d : ℕ} (S : Finset (Fin d)) :
    (Finset.univ.filter (fun f : Face d => free f = S)).card = 2 ^ (d - S.card) := by
  have hbij :
      (Finset.univ.filter (fun f : Face d => free f = S)).card =
        Fintype.card (↥(Sᶜ) → Bool) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun f i => (f.val i.val).getD false
        invFun := fun g =>
          ⟨fun i => if h : i ∈ S then none else some (g ⟨i, Finset.mem_compl.mpr h⟩), by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            ext i
            simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S <;> simp [hi]⟩
        left_inv := fun f => by
          ext i
          have hf : free f.val = S := (Finset.mem_filter.mp f.property).2
          by_cases hi : i ∈ S
          · have hnone : f.val i = none := by
              rw [← hf] at hi
              exact (Finset.mem_filter.mp hi).2
            simp [hi, hnone]
          · have hne : f.val i ≠ none := by
              intro hnone
              have hmem : i ∈ free f.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩
              rw [hf] at hmem
              exact hi hmem
            cases hval : f.val i with
            | none => exact (hne hval).elim
            | some b => simp [hi, hval]
        right_inv := fun g => by
          funext i
          have hnot : i.val ∉ S := Finset.mem_compl.mp i.property
          simp [hnot] }
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin]

lemma card_faces_dim_eq (d k : ℕ) :
    (Finset.univ.filter (fun f : Face d => dim f = k)).card = d.choose k * 2 ^ (d - k) := by
  have hpart :
      (Finset.univ.filter (fun f : Face d => dim f = k)).card =
        ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          (Finset.univ.filter (fun f : Face d => free f = S)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := free)
      (t := (Finset.univ : Finset (Fin d)).powersetCard k)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.card_eq_sum_ones]
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hf
        refine ⟨?_, hf⟩
        unfold dim
        rw [hf]
        exact (Finset.mem_powersetCard.mp hS).2
    · intro f hf
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
  rw [hpart]
  have hconst :
      ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        (Finset.univ.filter (fun f : Face d => free f = S)).card = 2 ^ (d - k) := by
    intro S hS
    rw [card_faces_with_free S, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma euclideanLength_le_budget {d m : ℕ} (p : Fin (m + 1) → Vertex d)
    (hp : Function.Injective p) (hS : Simple p) (t : ℕ) :
    euclideanLength p ≤ budget d t := by
  have hInj : Function.Injective (edgeFaces p) := (simple_iff_injective_edgeFaces p hp).mp hS
  have hm_le : m ≤ 2 ^ d - 1 := by
    have hcard := Fintype.card_le_of_injective p hp
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
    omega
  rw [euclideanLength_eq_sum_sqrt_dim]
  calc
    ∑ i : Fin m, Real.sqrt (dim (edgeFaces p i))
        ≤ ∑ i : Fin m, (Real.sqrt t + extra t (dim (edgeFaces p i))) :=
          Finset.sum_le_sum fun i _ => sqrt_le_sqrt_add_extra t _
    _ = (m : ℝ) * Real.sqrt t + ∑ i : Fin m, extra t (dim (edgeFaces p i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
    _ = (m : ℝ) * Real.sqrt t +
          ∑ k ∈ Finset.range (d + 1),
            ((Finset.univ.filter (fun i : Fin m => dim (edgeFaces p i) = k)).card : ℝ) *
              extra t k := by
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin m => dim (edgeFaces p i))
            (t := Finset.range (d + 1))]
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hcongr :
                ∑ i ∈ Finset.univ.filter (fun i : Fin m => dim (edgeFaces p i) = k),
                  extra t (dim (edgeFaces p i)) =
                ∑ _i ∈ Finset.univ.filter (fun i : Fin m => dim (edgeFaces p i) = k),
                  extra t k :=
              Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          · intro i _
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (dim_le _))
    _ ≤ ((2 ^ d - 1 : ℕ) : ℝ) * Real.sqrt t +
          ∑ k ∈ Finset.range (d + 1),
            ((d.choose k * 2 ^ (d - k) : ℕ) : ℝ) * extra t k := by
          refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (Real.sqrt_nonneg _)
          · refine mul_le_mul_of_nonneg_right ?_ (extra_nonneg t k)
            rw [← card_faces_dim_eq d k]
            have hle :
                (Finset.univ.filter (fun i : Fin m => dim (edgeFaces p i) = k)).card ≤
                  (Finset.univ.filter (fun f : Face d => dim f = k)).card := by
              rw [← Finset.card_image_of_injective _ hInj]
              refine Finset.card_le_card fun f hf => ?_
              rcases Finset.mem_image.mp hf with ⟨i, hi, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            exact_mod_cast hle
    _ = budget d t := rfl

end UpperBoundBudget

section DPCorrectness

def legalFrom {V F : Type*} (face : V → V → F) (n : ℕ) (x : V) (U : Finset V) (S : Finset F)
    (p : List V) : Prop :=
  p.length = n ∧ p.Nodup ∧ (∀ y ∈ p, y ∈ U) ∧ (CubeDP.faces face x p).Nodup ∧
    ∀ f ∈ CubeDP.faces face x p, f ∉ S

lemma legalFrom_cons_iff {V F : Type*} [DecidableEq V] [DecidableEq F]
    (face : V → V → F) (n : ℕ) (x y : V) (U : Finset V) (S : Finset F) (p : List V) :
    legalFrom face (n + 1) x U S (y :: p) ↔
      y ∈ U ∧ face x y ∉ S ∧ legalFrom face n y (U.erase y) (insert (face x y) S) p := by
  unfold legalFrom
  simp only [List.length_cons, Nat.add_right_cancel_iff, List.nodup_cons, List.mem_cons,
    forall_eq_or_imp, CubeDP.faces, Finset.mem_erase, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hlen, ⟨hynot, hnod⟩, ⟨hyU, hpU⟩, ⟨hfnot, hfnod⟩, ⟨hfS, hfS'⟩⟩
    refine ⟨hyU, hfS, hlen, hnod, ?_, hfnod, ?_⟩
    · intro z hz
      exact ⟨fun hzy => hynot (hzy ▸ hz), hpU z hz⟩
    · intro f hf
      exact ⟨fun hfeq => hfnot (hfeq ▸ hf), hfS' f hf⟩
  · rintro ⟨hyU, hfS, hlen, hnod, hpU, hfnod, hfS'⟩
    refine ⟨hlen, ⟨fun hymem => (hpU y hymem).1 rfl, hnod⟩,
      ⟨hyU, fun z hz => (hpU z hz).2⟩,
      ⟨fun hfmem => (hfS' (face x y) hfmem).1 rfl, hfnod⟩,
      ⟨hfS, fun f hf => (hfS' f hf).2⟩⟩

lemma best_spec {V F : Type*} [DecidableEq V] [DecidableEq F]
    (face : V → V → F) (dist : V → V → ℝ) :
    ∀ (n : ℕ) (x : V) (U : Finset V) (S : Finset F),
      (∀ w, CubeDP.best face dist n x U S = some w →
        legalFrom face n x U S w ∧
          ∀ v, legalFrom face n x U S v → CubeDP.weight dist x v ≤ CubeDP.weight dist x w) ∧
      (CubeDP.best face dist n x U S = none ↔ ¬ ∃ v, legalFrom face n x U S v)
  | 0, x, U, S => by
    unfold CubeDP.best
    constructor
    · intro w hw
      injection hw with h
      subst h
      refine ⟨⟨rfl, List.nodup_nil, by simp, List.nodup_nil, by simp [CubeDP.faces]⟩, ?_⟩
      intro v hv
      have hnil : v = [] := List.eq_nil_of_length_eq_zero hv.1
      subst hnil
      exact le_refl _
    · constructor
      · intro h; simp at h
      · intro h
        exfalso
        exact h ⟨[], rfl, List.nodup_nil, by simp, List.nodup_nil, by simp [CubeDP.faces]⟩
  | n + 1, x, U, S => by
    unfold CubeDP.best
    set fcand : V → Option (List V) := fun y =>
      if face x y ∈ S then none
      else (CubeDP.best face dist n y (U.erase y) (insert (face x y) S)).map (y :: ·)
    set cands : List (List V) := U.toList.filterMap fcand
    have hcand_mem : ∀ w ∈ cands, legalFrom face (n + 1) x U S w := by
      intro w hw
      rcases List.mem_filterMap.mp hw with ⟨y, hyU, hfy⟩
      have hyU' : y ∈ U := Finset.mem_toList.mp hyU
      dsimp only [fcand] at hfy
      by_cases hfS : face x y ∈ S
      · simp [hfS] at hfy
      · rw [if_neg hfS] at hfy
        rcases Option.map_eq_some_iff.mp hfy with ⟨w', hw', rfl⟩
        have ih := (best_spec face dist n y (U.erase y) (insert (face x y) S)).1 w' hw'
        exact (legalFrom_cons_iff face n x y U S w').mpr ⟨hyU', hfS, ih.1⟩
    have hlegal_dom : ∀ v, legalFrom face (n + 1) x U S v →
        ∃ w ∈ cands, CubeDP.weight dist x v ≤ CubeDP.weight dist x w := by
      intro v hv
      cases v with
      | nil => simp [legalFrom] at hv
      | cons y v' =>
        rcases (legalFrom_cons_iff face n x y U S v').mp hv with ⟨hyU, hfS, hv'⟩
        have ih := best_spec face dist n y (U.erase y) (insert (face x y) S)
        have hne : CubeDP.best face dist n y (U.erase y) (insert (face x y) S) ≠ none := by
          intro hnone
          exact (ih.2.mp hnone) ⟨v', hv'⟩
        rcases Option.ne_none_iff_exists'.mp hne with ⟨w', hw'⟩
        have hw'_spec := ih.1 w' hw'
        refine ⟨y :: w', ?_, ?_⟩
        · refine List.mem_filterMap.mpr ⟨y, Finset.mem_toList.mpr hyU, ?_⟩
          dsimp only [fcand]
          rw [if_neg hfS, hw']
          rfl
        · unfold CubeDP.weight
          linarith [hw'_spec.2 v' hv']
    constructor
    · intro w hw
      have hw_mem : w ∈ cands := List.argmax_mem hw
      refine ⟨hcand_mem w hw_mem, fun v hv => ?_⟩
      obtain ⟨u, hu_mem, hvu⟩ := hlegal_dom v hv
      exact hvu.trans (List.le_of_mem_argmax hu_mem hw)
    · constructor
      · intro hnone ⟨v, hv⟩
        obtain ⟨u, hu_mem, _⟩ := hlegal_dom v hv
        have hnil : cands = [] := List.argmax_eq_none.mp hnone
        rw [hnil] at hu_mem
        simp at hu_mem
      · intro hno
        apply List.argmax_eq_none.mpr
        cases hc : cands with
        | nil => rfl
        | cons w ws =>
          exfalso
          have hw_mem : w ∈ cands := by rw [hc]; simp
          exact hno ⟨w, hcand_mem w hw_mem⟩

lemma legalFrom_top_iff {d : ℕ} (n : ℕ) (x : Vertex d) (p : List (Vertex d)) :
    legalFrom face n x (Finset.univ.erase x) ∅ p ↔ legalTail n x p := by
  unfold legalFrom legalTail
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, not_false_eq_true,
    implies_true, and_true, List.nodup_cons]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ⟨fun hx => h3 x hx rfl, h2⟩, h4⟩
  · rintro ⟨h1, ⟨hx, h2⟩, h4⟩
    exact ⟨h1, h2, fun y hy hxy => hx (hxy ▸ hy), h4⟩

lemma bestTail_correct (d n : ℕ) (x : Vertex d) :
    (∀ w, bestTail n x = some w → legalTail n x w ∧
      ∀ v, legalTail n x v → tailLength x v ≤ tailLength x w) ∧
    (bestTail n x = none ↔ ¬ ∃ v, legalTail n x v) := by
  have h := best_spec face (fun a b : Vertex d => dist (point a) (point b))
    n x (Finset.univ.erase x) ∅
  unfold bestTail tailLength
  constructor
  · intro w hw
    have h1 := h.1 w hw
    exact ⟨(legalFrom_top_iff n x w).mp h1.1,
      fun v hv => h1.2 v ((legalFrom_top_iff n x v).mpr hv)⟩
  · rw [h.2]
    constructor
    · rintro hno ⟨v, hv⟩
      exact hno ⟨v, (legalFrom_top_iff n x v).mpr hv⟩
    · rintro hno ⟨v, hv⟩
      exact hno ⟨v, (legalFrom_top_iff n x v).mp hv⟩

end DPCorrectness

section BinomialSpectrumPath

def zmod2ToBool (z : ZMod 2) : Bool := decide (z ≠ 0)

lemma zmod2ToBool_injective : Function.Injective zmod2ToBool := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

lemma zmod2ToBool_ne_iff (a b : ZMod 2) :
    zmod2ToBool a ≠ zmod2ToBool b ↔ a + b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> decide

lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (h : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact (h rfl).elim
  · rfl

/-- Elementary involution on `Fin d -> ZMod 2` sending `a` (with `a i0 = 1`) to `Pi.single i0 1`. -/
def transv {d : ℕ} (a : Fin d → ZMod 2) (i0 : Fin d) (x : Fin d → ZMod 2) : Fin d → ZMod 2 :=
  fun j => if j = i0 then x i0 else x j + a j * x i0

lemma transv_add {d : ℕ} (a : Fin d → ZMod 2) (i0 : Fin d) (x y : Fin d → ZMod 2) :
    transv a i0 (x + y) = transv a i0 x + transv a i0 y := by
  funext j
  simp only [Pi.add_apply, transv]
  split_ifs <;> ring

lemma transv_involutive {d : ℕ} (a : Fin d → ZMod 2) (i0 : Fin d) :
    Function.Involutive (transv a i0) := by
  intro x
  funext j
  simp only [transv]
  split_ifs with h1
  · rw [h1]
  · simp only [add_assoc, zmod2_add_self, add_zero]

lemma transv_self {d : ℕ} {a : Fin d → ZMod 2} {i0 : Fin d} (h : a i0 = 1) :
    transv a i0 a = Pi.single i0 1 := by
  funext j
  unfold transv
  split_ifs with hj
  · subst hj; simp [h]
  · rw [Pi.single_eq_of_ne hj, h, mul_one, zmod2_add_self]

lemma transv_single_of_ne {d : ℕ} (a : Fin d → ZMod 2) {i0 i1 : Fin d} (hne : i1 ≠ i0) :
    transv a i0 (Pi.single i1 1) = Pi.single i1 1 := by
  funext j
  unfold transv
  have h0 : (Pi.single i1 (1 : ZMod 2) : Fin d → ZMod 2) i0 = 0 := Pi.single_eq_of_ne hne.symm 1
  split_ifs with hj
  · subst hj; rfl
  · rw [h0, mul_zero, add_zero]

lemma exists_addEquiv_two_units {d : ℕ} {w0 w1 : Fin d → ZMod 2}
    (h0 : w0 ≠ 0) (h1 : w1 ≠ 0) (hne : w0 ≠ w1) :
    ∃ (e : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)) (i0 i1 : Fin d),
      e w0 = Pi.single i0 1 ∧ e w1 = Pi.single i1 1 := by
  have hi0_ex : ∃ i0 : Fin d, w0 i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (funext hall)
  obtain ⟨i0, hi0ne⟩ := hi0_ex
  have hi0 : w0 i0 = 1 := zmod2_eq_one_of_ne_zero hi0ne
  let e1 : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2) :=
    { toFun := transv w0 i0
      invFun := transv w0 i0
      left_inv := transv_involutive w0 i0
      right_inv := transv_involutive w0 i0
      map_add' := transv_add w0 i0 }
  set w1' := e1 w1
  have hw1'_ne0 : w1' ≠ 0 := by
    intro hz
    exact h1 (e1.injective (by simpa [w1'] using hz))
  have hw1'_ne_single : w1' ≠ Pi.single i0 1 := by
    intro hsing
    have : e1 w1 = e1 w0 := by
      change w1' = transv w0 i0 w0
      rw [transv_self hi0, hsing]
    exact hne (e1.injective this).symm
  have hi1_ex : ∃ i1 : Fin d, i1 ≠ i0 ∧ w1' i1 ≠ 0 := by
    by_contra hall
    push Not at hall
    by_cases hval : w1' i0 = 0
    · apply hw1'_ne0
      funext j
      by_cases hj : j = i0
      · subst hj; exact hval
      · exact hall j hj
    · apply hw1'_ne_single
      funext j
      by_cases hj : j = i0
      · subst hj; simp [zmod2_eq_one_of_ne_zero hval]
      · rw [Pi.single_eq_of_ne hj]
        exact hall j hj
  obtain ⟨i1, hi1ne, hi1nz⟩ := hi1_ex
  have hi1 : w1' i1 = 1 := zmod2_eq_one_of_ne_zero hi1nz
  let e2 : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2) :=
    { toFun := transv w1' i1
      invFun := transv w1' i1
      left_inv := transv_involutive w1' i1
      right_inv := transv_involutive w1' i1
      map_add' := transv_add w1' i1 }
  refine ⟨e1.trans e2, i0, i1, ?_, ?_⟩
  · change transv w1' i1 (transv w0 i0 w0) = Pi.single i0 1
    rw [transv_self hi0, transv_single_of_ne w1' hi1ne.symm]
  · change transv w1' i1 w1' = Pi.single i1 1
    exact transv_self hi1

lemma wt_single {d : ℕ} (i0 : Fin d) :
    (Finset.univ.filter (fun j : Fin d => (Pi.single i0 (1 : ZMod 2) : Fin d → ZMod 2) j ≠ 0)).card = 1 := by
  have hfilt :
      (Finset.univ.filter (fun j : Fin d => (Pi.single i0 (1 : ZMod 2) : Fin d → ZMod 2) j ≠ 0)) =
        {i0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i0
    · subst hj; simp
    · simp [hj]
  rw [hfilt, Finset.card_singleton]

lemma card_vec_weight_eq (d k : ℕ) :
    (Finset.univ.filter (fun v : Fin d → ZMod 2 =>
      (Finset.univ.filter (fun j : Fin d => v j ≠ 0)).card = k)).card = d.choose k := by
  have hbij :
      (Finset.univ.filter (fun v : Fin d → ZMod 2 =>
        (Finset.univ.filter (fun j : Fin d => v j ≠ 0)).card = k)).card =
      ((Finset.univ : Finset (Fin d)).powersetCard k).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun v =>
          ⟨Finset.univ.filter (fun j : Fin d => v.val j ≠ 0),
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp v.property).2⟩⟩
        invFun := fun S =>
          ⟨fun j => if j ∈ S.val then 1 else 0, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hf : Finset.univ.filter (fun j : Fin d => (if j ∈ S.val then (1 : ZMod 2) else 0) ≠ 0) =
                S.val := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hj : j ∈ S.val <;> simp [hj]
            rw [hf]
            exact (Finset.mem_powersetCard.mp S.property).2⟩
        left_inv := fun v => by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hj : v.val j = 0
          · simp [hj]
          · simp [zmod2_eq_one_of_ne_zero hj]
        right_inv := fun S => by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hj : j ∈ S.val <;> simp [hj] }
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma exists_binomial_spectrum_path (d : ℕ) :
    ∃ p : Fin ((2 ^ d - 1) + 1) → Vertex d, Function.Injective p ∧ Simple p ∧
      (∀ k : ℕ, 0 < k →
        (Finset.univ.filter (fun i => dim (edgeFaces p i) = k)).card = d.choose k) ∧
      euclideanLength p = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * Real.sqrt k := by
  have hlen_from_counts :
      ∀ (p : Fin ((2 ^ d - 1) + 1) → Vertex d),
        (∀ k : ℕ, 0 < k →
          (Finset.univ.filter (fun i => dim (edgeFaces p i) = k)).card = d.choose k) →
        euclideanLength p = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * Real.sqrt k := by
    intro p hcnt
    rw [euclideanLength_eq_sum_sqrt_dim]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin (2 ^ d - 1) => dim (edgeFaces p i))
      (t := Finset.range (d + 1))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hcongr :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d - 1) => dim (edgeFaces p i) = k),
            Real.sqrt (dim (edgeFaces p i)) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 ^ d - 1) => dim (edgeFaces p i) = k),
            Real.sqrt k :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [hcnt k (Nat.pos_of_ne_zero hk0)]
    · intro i _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (dim_le _))
  match d with
  | 0 =>
    let p : Fin ((2 ^ 0 - 1) + 1) → Vertex 0 := fun _ => Fin.elim0
    have hp : Function.Injective p := fun i j _ => Fin.ext (by omega)
    refine ⟨p, hp, ?_, ?_, ?_⟩
    · rw [simple_iff_injective_edgeFaces p hp]
      intro i; exact Fin.elim0 i
    · intro k hk
      have hc : (0 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt hk
      rw [hc]
      simp
    · exact hlen_from_counts p (fun k hk => by
        rw [Nat.choose_eq_zero_of_lt hk]; simp)
  | 1 =>
    let p : Fin ((2 ^ 1 - 1) + 1) → Vertex 1 := fun i _ => decide (i.val = 1)
    have hp : Function.Injective p := by
      intro i j h
      have h0 := congrArg (fun f : Vertex 1 => f 0) h
      fin_cases i <;> fin_cases j <;> simp_all [p]
    have hcnt : ∀ k : ℕ, 0 < k →
        (Finset.univ.filter (fun i : Fin (2 ^ 1 - 1) => dim (edgeFaces p i) = k)).card =
          (1 : ℕ).choose k := by
      intro k hk
      let i0 : Fin (2 ^ 1 - 1) := ⟨0, by decide⟩
      have hdim0 : dim (edgeFaces p i0) = 1 := by
        unfold dim free edgeFaces face p i0
        decide
      by_cases hk1 : k = 1
      · subst hk1
        have hf : Finset.univ.filter (fun i : Fin (2 ^ 1 - 1) => dim (edgeFaces p i) = 1) =
            {i0} := by
          ext i
          have hi : i = i0 := Fin.ext (by omega)
          rw [hi]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hdim0]
        rw [hf, Finset.card_singleton]; rfl
      · have hgt : 1 < k := by omega
        rw [Nat.choose_eq_zero_of_lt hgt]
        have hf : Finset.univ.filter (fun i : Fin (2 ^ 1 - 1) => dim (edgeFaces p i) = k) = ∅ := by
          ext i
          have hi : i = i0 := Fin.ext (by omega)
          rw [hi]
          simp [hdim0, Ne.symm hk1]
        rw [hf, Finset.card_empty]
    refine ⟨p, hp, ?_, hcnt, hlen_from_counts p hcnt⟩
    rw [simple_iff_injective_edgeFaces p hp]
    intro i j _
    exact Fin.ext (by omega)
  | d' + 2 =>
    classical
    set d := d' + 2
    have hd2 : 2 ≤ d := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let K := GaloisField 2 d
    let : Fintype K := Fintype.ofFinite K
    have hcardK : Fintype.card K = 2 ^ d := by
      have hc := GaloisField.card 2 d (by omega)
      simpa [Nat.card_eq_fintype_card] using hc
    have hfrK : Module.finrank (ZMod 2) K = d := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
      rw [hcardK, ZMod.card 2] at h1
      exact (Nat.pow_right_injective (by norm_num : 1 < 2) h1).symm
    let b0 : Module.Basis (Fin d) (ZMod 2) K :=
      (Module.finBasis (ZMod 2) K).reindex (finCongr hfrK)
    let e0 : K ≃+ (Fin d → ZMod 2) := b0.equivFun.toAddEquiv
    have hchar2 : ∀ x : K, x + x = 0 := by
      intro x
      have := CharTwo.add_self_eq_zero x
      exact this
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hcardU : Fintype.card Kˣ = 2 ^ d - 1 := by
      rw [Fintype.card_units, hcardK]
    have hord : orderOf g = 2 ^ d - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
    have hpow_ge : 4 ≤ 2 ^ d := by
      have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
      norm_num at this; exact this
    have hg_ne1 : (g : K) ≠ 1 := by
      intro h1
      have hg1 : g = 1 := Units.ext h1
      rw [hg1, orderOf_one] at hord
      omega
    have hg1_ne0 : (g : K) + 1 ≠ 0 := by
      intro h0
      apply hg_ne1
      have := congrArg (· + (1 : K)) h0
      simpa [add_assoc, hchar2] using this
    let u0 : K := 1
    let u1 : K := 1 + ((g⁻¹ : Kˣ) : K)
    have hu0_ne0 : u0 ≠ 0 := one_ne_zero
    have hu1_ne0 : u1 ≠ 0 := by
      intro h0
      apply hg_ne1
      have hinv1 : ((g⁻¹ : Kˣ) : K) = 1 := by
        have := congrArg ((1 : K) + ·) h0
        simpa [u1, ← add_assoc, hchar2] using this
      have : g⁻¹ = 1 := Units.ext hinv1
      exact congrArg Units.val (inv_eq_one.mp this)
    have hu0_ne_u1 : u0 ≠ u1 := by
      intro heq
      have : ((g⁻¹ : Kˣ) : K) = 0 := by
        have := congrArg ((1 : K) + ·) heq
        simpa [u0, u1, ← add_assoc, hchar2] using this.symm
      exact Units.ne_zero g⁻¹ this
    have hw0_ne0 : e0 u0 ≠ 0 := fun h => hu0_ne0 (e0.injective (by simpa using h))
    have hw1_ne0 : e0 u1 ≠ 0 := fun h => hu1_ne0 (e0.injective (by simpa using h))
    have hw_ne : e0 u0 ≠ e0 u1 := fun h => hu0_ne_u1 (e0.injective h)
    obtain ⟨eL, i0, i1, heu0, heu1⟩ := exists_addEquiv_two_units hw0_ne0 hw1_ne0 hw_ne
    let φ : K ≃+ (Fin d → ZMod 2) := e0.trans eL
    have hφu0 : φ u0 = Pi.single i0 1 := heu0
    have hφu1 : φ u1 = Pi.single i1 1 := heu1
    have hsub_add : 2 ^ d - 1 + 1 = 2 ^ d := by omega
    let q : Fin ((2 ^ d - 1) + 1) → K := fun i =>
      if h : i.val = 0 then 0 else ((g ^ (i.val - 1) : Kˣ) : K)
    let p : Fin ((2 ^ d - 1) + 1) → Vertex d := fun i j => zmod2ToBool (φ (q i) j)
    have hq_inj : Function.Injective q := by
      intro a b hab
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact Fin.ext (ha.trans hb.symm)
      · simp only [q, ha, hb, ↓reduceDIte] at hab
        exact (Units.ne_zero (g ^ (b.val - 1)) hab.symm).elim
      · simp only [q, ha, hb, ↓reduceDIte] at hab
        exact (Units.ne_zero (g ^ (a.val - 1)) hab).elim
      · simp only [q, ha, hb, ↓reduceDIte] at hab
        have hu : g ^ (a.val - 1) = g ^ (b.val - 1) := Units.ext hab
        have hlt_a : a.val - 1 < orderOf g := by rw [hord]; omega
        have hlt_b : b.val - 1 < orderOf g := by rw [hord]; omega
        have hmod : (a.val - 1) % orderOf g = (b.val - 1) % orderOf g :=
          pow_eq_pow_iff_modEq.mp hu
        rw [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hmod
        exact Fin.ext (by omega)
    have hp_inj : Function.Injective p := by
      intro a b hab
      apply hq_inj
      apply φ.injective
      funext j
      exact zmod2ToBool_injective (congrArg (fun f : Vertex d => f j) hab)
    let z0 : Fin (2 ^ d - 1) := ⟨0, by omega⟩
    let δ : Fin (2 ^ d - 1) → K := fun i => q i.castSucc + q i.succ
    have hδ0 : δ z0 = u0 := by
      simp [δ, q, u0, z0]
    have hδ_pos : ∀ i : Fin (2 ^ d - 1), i.val ≠ 0 →
        δ i = ((g ^ (i.val - 1) : Kˣ) : K) * ((g : K) + 1) := by
      intro i hi
      have hsucc : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
      simp only [δ, q, Fin.val_castSucc, Fin.val_succ, hi, hsucc, ↓reduceDIte, Nat.add_sub_cancel]
      have hpow : (g ^ i.val : Kˣ) = g ^ (i.val - 1) * g := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow, Units.val_mul]
      ring
    have hδ_pos_inj : ∀ i j : Fin (2 ^ d - 1), i.val ≠ 0 → j.val ≠ 0 → δ i = δ j → i = j := by
      intro i j hi hj heq
      rw [hδ_pos i hi, hδ_pos j hj] at heq
      have h1 := mul_right_cancel₀ hg1_ne0 heq
      have hu : g ^ (i.val - 1) = g ^ (j.val - 1) := Units.ext h1
      have hlt_i : i.val - 1 < orderOf g := by rw [hord]; omega
      have hlt_j : j.val - 1 < orderOf g := by rw [hord]; omega
      have hmod : (i.val - 1) % orderOf g = (j.val - 1) % orderOf g :=
        pow_eq_pow_iff_modEq.mp hu
      rw [Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_j] at hmod
      exact Fin.ext (by omega)
    have hδ_pos_ne_u1 : ∀ i : Fin (2 ^ d - 1), i.val ≠ 0 → δ i ≠ u1 := by
      intro i hi heq
      rw [hδ_pos i hi] at heq
      have hu1_eq : u1 = ((g⁻¹ : Kˣ) : K) * ((g : K) + 1) := by
        dsimp only [u1]
        rw [mul_add, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hu1_eq] at heq
      have h1 := mul_right_cancel₀ hg1_ne0 heq
      have hinv : g⁻¹ = g ^ (orderOf g - 1) := by
        have hmul : g ^ (orderOf g - 1) * g = 1 := by
          rw [← pow_succ]
          have : orderOf g - 1 + 1 = orderOf g := by rw [hord]; omega
          rw [this, pow_orderOf_eq_one]
        exact (eq_inv_of_mul_eq_one_left hmul).symm
      have hu : g ^ (i.val - 1) = g ^ (orderOf g - 1) := by
        rw [← hinv]; exact Units.ext h1
      have hlt_i : i.val - 1 < orderOf g := by rw [hord]; omega
      have hlt_o : orderOf g - 1 < orderOf g := by rw [hord]; omega
      have hmod : (i.val - 1) % orderOf g = (orderOf g - 1) % orderOf g :=
        pow_eq_pow_iff_modEq.mp hu
      rw [Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_o] at hmod
      rw [hord] at hmod
      omega
    have hfree_eq : ∀ i : Fin (2 ^ d - 1),
        free (edgeFaces p i) = Finset.univ.filter (fun j : Fin d => φ (δ i) j ≠ 0) := by
      intro i
      ext j
      simp only [free, edgeFaces, Finset.mem_filter, Finset.mem_univ, true_and, face_eq_none_iff]
      change zmod2ToBool (φ (q i.castSucc) j) ≠ zmod2ToBool (φ (q i.succ) j) ↔
        φ (q i.castSucc + q i.succ) j ≠ 0
      rw [zmod2ToBool_ne_iff, map_add, Pi.add_apply]
    have hdim_eq : ∀ i : Fin (2 ^ d - 1),
        dim (edgeFaces p i) = (Finset.univ.filter (fun j : Fin d => φ (δ i) j ≠ 0)).card := by
      intro i
      unfold dim
      rw [hfree_eq i]
    have hSimple : Simple p := by
      rw [simple_iff_injective_edgeFaces p hp_inj]
      intro a b hab
      have hfree_ab : free (edgeFaces p a) = free (edgeFaces p b) := congrArg free hab
      rw [hfree_eq a, hfree_eq b] at hfree_ab
      have hδ_ab : δ a = δ b := by
        apply φ.injective
        funext j
        have hj : φ (δ a) j ≠ 0 ↔ φ (δ b) j ≠ 0 := by
          have := Finset.ext_iff.mp hfree_ab j
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
        by_cases h1 : φ (δ a) j = 0
        · have h2 : φ (δ b) j = 0 := by
            by_contra hn; exact hj.mpr hn h1
          exact h1.trans h2.symm
        · have h2 : φ (δ b) j ≠ 0 := hj.mp h1
          exact (zmod2_eq_one_of_ne_zero h1).trans (zmod2_eq_one_of_ne_zero h2).symm
      have hnot_zero : ∀ c : Fin (2 ^ d - 1), c.val ≠ 0 →
          edgeFaces p z0 = edgeFaces p c → δ z0 = δ c → False := by
        intro c hc0 hface_c hδc_eq
        have hδc : δ c = u0 := hδc_eq.symm.trans hδ0
        have hface_ag : ∀ j : Fin d, j ≠ i0 → φ (q c.castSucc) j = 0 := by
          intro j hj
          have hfj := congrArg (fun f : Face d => f j) hface_c
          have h0j : φ (q z0.castSucc) j = 0 := by simp [q, z0]
          have h1j : φ (q z0.succ) j = 0 := by
            have hq1 : q z0.succ = u0 := by simp [q, u0, z0]
            rw [hq1, hφu0, Pi.single_eq_of_ne hj]
          have hleft : edgeFaces p z0 j = some false := by
            change face (p _) (p _) j = some false
            rw [face_eq_some_false_iff]
            simp [p, zmod2ToBool, h0j, h1j]
          rw [hleft] at hfj
          have hright : p c.castSucc j = false :=
            ((face_eq_some_false_iff _ _ j).mp hfj.symm).1
          simp only [p, zmod2ToBool, decide_eq_false_iff_not, not_not] at hright
          exact hright
        have hqc_cases : q c.castSucc = 0 ∨ q c.castSucc = u0 := by
          by_cases hval : φ (q c.castSucc) i0 = 0
          · left
            apply φ.injective
            funext j
            by_cases hj : j = i0
            · subst hj; simpa using hval
            · simpa using hface_ag j hj
          · right
            apply φ.injective
            rw [hφu0]
            funext j
            by_cases hj : j = i0
            · subst hj; simp [zmod2_eq_one_of_ne_zero hval]
            · rw [Pi.single_eq_of_ne hj]
              exact hface_ag j hj
        rcases hqc_cases with hq0 | hq1
        · have hccast : c.castSucc = ⟨0, by omega⟩ := hq_inj (by simpa [q] using hq0)
          exact hc0 (congrArg Fin.val hccast)
        · have hq2 : q c.succ = 0 := by
            have hsum : q c.castSucc + q c.succ = u0 := hδc
            rw [hq1] at hsum
            have := congrArg (u0 + ·) hsum
            simpa [← add_assoc, hchar2] using this
          have hcsucc : c.succ = ⟨0, by omega⟩ := hq_inj (by rw [hq2]; simp [q])
          exact absurd (congrArg Fin.val hcsucc) (by simp)
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · have ha_eq : a = z0 := Fin.ext ha0
        rw [ha_eq] at hab hδ_ab
        exact (hnot_zero b hb0 hab hδ_ab).elim
      · have hb_eq : b = z0 := Fin.ext hb0
        rw [hb_eq] at hab hδ_ab
        exact (hnot_zero a ha0 hab.symm hδ_ab.symm).elim
      · exact hδ_pos_inj a b ha0 hb0 hδ_ab
    -- Bijection `ψ : Fin (2^d - 1) ≃ {x : K // x ≠ 0}` preserving Hamming weight!
    let ψFun : Fin (2 ^ d - 1) → {x : K // x ≠ 0} := fun i =>
      if h : i.val = 0 then ⟨u1, hu1_ne0⟩
      else ⟨δ i, by
        rw [hδ_pos i h]
        exact mul_ne_zero (Units.ne_zero _) hg1_ne0⟩
    have hψ_inj : Function.Injective ψFun := by
      intro a b hab
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact Fin.ext (ha.trans hb.symm)
      · simp only [ψFun, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
        exact (hδ_pos_ne_u1 b hb hab.symm).elim
      · simp only [ψFun, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
        exact (hδ_pos_ne_u1 a ha hab).elim
      · simp only [ψFun, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
        exact hδ_pos_inj a b ha hb hab
    have hcard_nz : Fintype.card {x : K // x ≠ 0} = 2 ^ d - 1 := by
      rw [Fintype.card_subtype_compl, hcardK, Fintype.card_unique]
    have hψ_bij : Function.Bijective ψFun :=
      (Fintype.bijective_iff_injective_and_card ψFun).mpr ⟨hψ_inj, by rw [Fintype.card_fin, hcard_nz]⟩
    let ψ := Equiv.ofBijective ψFun hψ_bij
    have hwt_eq : ∀ i : Fin (2 ^ d - 1),
        dim (edgeFaces p i) =
          (Finset.univ.filter (fun j : Fin d => φ (ψ i).val j ≠ 0)).card := by
      intro i
      rw [hdim_eq i]
      by_cases hi : i.val = 0
      · have hi0' : i = z0 := Fin.ext hi
        rw [hi0']
        simp only [ψ, Equiv.ofBijective_apply, ψFun, z0, ↓reduceDIte, hδ0, hφu0, hφu1, wt_single]
      · simp only [ψ, Equiv.ofBijective_apply, ψFun, hi, ↓reduceDIte]
    have hcnt : ∀ k : ℕ, 0 < k →
        (Finset.univ.filter (fun i : Fin (2 ^ d - 1) => dim (edgeFaces p i) = k)).card =
          d.choose k := by
      intro k hk
      rw [← card_vec_weight_eq d k]
      have h1 :
          (Finset.univ.filter (fun i : Fin (2 ^ d - 1) => dim (edgeFaces p i) = k)).card =
          (Finset.univ.filter (fun x : {x : K // x ≠ 0} =>
            (Finset.univ.filter (fun j : Fin d => φ x.val j ≠ 0)).card = k)).card := by
        refine Finset.card_bij (fun i _ => ψ i) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, (hwt_eq i).symm.trans hi.2⟩
        · intro a _ b _ hab
          exact ψ.injective hab
        · intro x hx
          refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hwt_eq, ψ.apply_symm_apply]
          exact hx.2
      rw [h1]
      refine Finset.card_bij (fun x _ => φ x.val) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2⟩
      · intro a _ b _ hab
        exact Subtype.ext (φ.injective hab)
      · intro v hv
        rw [Finset.mem_filter] at hv
        have hv_ne0 : v ≠ 0 := by
          intro hz
          subst hz
          have : (0 : ℕ) = k := by simpa using hv.2
          omega
        have hx_ne0 : φ.symm v ≠ 0 := fun h => hv_ne0 (by
          have := congrArg φ h
          simpa using this)
        refine ⟨⟨φ.symm v, hx_ne0⟩, ?_, φ.apply_symm_apply v⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa using hv.2⟩
    exact ⟨p, hp_inj, hSimple, hcnt, hlen_from_counts p hcnt⟩

end BinomialSpectrumPath

section BTreeCertificates

/-- Complete binary tree with 8-wide leaves for O(log N) kernel lookups (depth <= 6 for N = 512). -/
inductive BTree : Type
  | leaf8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : BTree
  | node (l r : BTree) : BTree

open BTree

def BTree.get : ℕ → BTree → ℕ → ℕ
  | 0, leaf8 a0 a1 a2 a3 a4 a5 a6 a7, i =>
      match i % 8 with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
      | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7
  | k + 1, node l r, i =>
      if i < 2 ^ (k + 3) then l.get k i else r.get k (i - 2 ^ (k + 3))
  | _, _, _ => 0

def toVertex (d n : ℕ) : Vertex d :=
  fun i => n.testBit i.val

def faceCode (d u v : ℕ) : ℕ :=
  let diff := u ^^^ v
  let mask := 2 ^ d - 1
  diff * 2 ^ d + (u &&& (mask ^^^ diff))

def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x => (if x.testBit d then 1 else 0) + popcount d x

lemma popcount_eq_card_filter : ∀ (d x : ℕ),
    popcount d x = (Finset.univ.filter (fun i : Fin d => x.testBit i.val = true)).card
  | 0, _ => by simp [popcount]
  | d + 1, x => by
    rw [popcount, popcount_eq_card_filter d x]
    have hsplit :
        (Finset.univ.filter (fun i : Fin (d + 1) => x.testBit i.val = true)).card =
          (if x.testBit d then 1 else 0) +
            (Finset.univ.filter (fun i : Fin d => x.testBit i.val = true)).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
    exact hsplit.symm

lemma dim_face_toVertex (d u v : ℕ) :
    dim (face (toVertex d u) (toVertex d v)) = popcount d (u ^^^ v) := by
  rw [popcount_eq_card_filter]
  unfold dim free
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, face_eq_none_iff, toVertex,
    Nat.testBit_xor]
  cases u.testBit i.val <;> cases v.testBit i.val <;> simp

lemma testBit_eq_false_of_lt_pow {u d i : ℕ} (hu : u < 2 ^ d) (hi : d ≤ i) :
    u.testBit i = false := by
  have hlt : u < 2 ^ i := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hi)
  exact Nat.testBit_lt_two_pow hlt

lemma testBit_two_pow_sub_one_lt {d i : ℕ} (hi : i < d) :
    (2 ^ d - 1).testBit i = true := by
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

lemma faceCode_eq_of_face_eq {d u1 v1 u2 v2 : ℕ}
    (hu1 : u1 < 2 ^ d) (hv1 : v1 < 2 ^ d) (hu2 : u2 < 2 ^ d) (hv2 : v2 < 2 ^ d)
    (hf : face (toVertex d u1) (toVertex d v1) = face (toVertex d u2) (toVertex d v2)) :
    faceCode d u1 v1 = faceCode d u2 v2 := by
  have hdiff : u1 ^^^ v1 = u2 ^^^ v2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    by_cases hi : i < d
    · have hfi := congrArg (fun f : Face d => f ⟨i, hi⟩) hf
      have hiff : toVertex d u1 ⟨i, hi⟩ ≠ toVertex d v1 ⟨i, hi⟩ ↔
          toVertex d u2 ⟨i, hi⟩ ≠ toVertex d v2 ⟨i, hi⟩ := by
        rw [← face_eq_none_iff, ← face_eq_none_iff, hfi]
      simp only [toVertex] at hiff
      cases hu1' : u1.testBit i <;> cases hv1' : v1.testBit i <;>
        cases hu2' : u2.testBit i <;> cases hv2' : v2.testBit i <;>
        simp_all
    · have hge : d ≤ i := by omega
      rw [testBit_eq_false_of_lt_pow hu1 hge, testBit_eq_false_of_lt_pow hv1 hge,
        testBit_eq_false_of_lt_pow hu2 hge, testBit_eq_false_of_lt_pow hv2 hge]
  have hfix : u1 &&& ((2 ^ d - 1) ^^^ (u1 ^^^ v1)) = u2 &&& ((2 ^ d - 1) ^^^ (u2 ^^^ v2)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor]
    by_cases hi : i < d
    · have hm := testBit_two_pow_sub_one_lt hi
      have hfi := congrArg (fun f : Face d => f ⟨i, hi⟩) hf
      have hiff : (toVertex d u1 ⟨i, hi⟩ = true ∧ toVertex d v1 ⟨i, hi⟩ = true) ↔
          (toVertex d u2 ⟨i, hi⟩ = true ∧ toVertex d v2 ⟨i, hi⟩ = true) := by
        rw [← face_eq_some_true_iff, ← face_eq_some_true_iff, hfi]
      simp only [toVertex] at hiff
      rw [hm]
      cases hu1' : u1.testBit i <;> cases hv1' : v1.testBit i <;>
        cases hu2' : u2.testBit i <;> cases hv2' : v2.testBit i <;>
        simp_all
    · have hge : d ≤ i := by omega
      rw [testBit_eq_false_of_lt_pow hu1 hge, testBit_eq_false_of_lt_pow hu2 hge]
      simp
  unfold faceCode
  dsimp only
  rw [hfix, hdiff]

def allBelow (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, base, lim => if base < lim then P base else true
  | depth + 1, base, lim =>
      if lim ≤ base then true
      else allBelow P depth base lim && allBelow P depth (base + 2 ^ depth) lim

lemma allBelow_spec (P : ℕ → Bool) :
    ∀ (depth base lim : ℕ), allBelow P depth base lim = true →
      ∀ i, base ≤ i → i < base + 2 ^ depth → i < lim → P i = true
  | 0, base, lim, h, i, hlo, hhi, hlim => by
    have heq : i = base := by omega
    subst heq
    simpa [allBelow, hlim] using h
  | depth + 1, base, lim, h, i, hlo, hhi, hlim => by
    have hnot : ¬ (lim ≤ base) := by omega
    simp only [allBelow, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hmid : i < base + 2 ^ depth
    · exact allBelow_spec P depth base lim h.1 i hlo hmid hlim
    · exact allBelow_spec P depth (base + 2 ^ depth) lim h.2 i (by omega)
        (by rw [Nat.pow_succ] at hhi; omega) hlim

def countBelow (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, base, lim => if base < lim && f base == k then 1 else 0
  | depth + 1, base, lim =>
      if lim ≤ base then 0
      else countBelow f k depth base lim + countBelow f k depth (base + 2 ^ depth) lim

lemma countBelow_spec (f : ℕ → ℕ) (k : ℕ) :
    ∀ (depth base lim : ℕ),
      countBelow f k depth base lim =
        ((Finset.Ico base (min (base + 2 ^ depth) lim)).filter (fun i => f i = k)).card
  | 0, base, lim => by
    unfold countBelow
    by_cases hlt : base < lim
    · have hmin : min (base + 2 ^ 0) lim = base + 1 := by omega
      rw [hmin, Nat.Ico_succ_singleton, Finset.filter_singleton]
      by_cases hfk : f base = k <;> simp [hlt, hfk]
    · have hmin : min (base + 2 ^ 0) lim ≤ base := by omega
      rw [Finset.Ico_eq_empty_of_le hmin, Finset.filter_empty, Finset.card_empty]
      simp [hlt]
  | depth + 1, base, lim => by
    unfold countBelow
    by_cases hle : lim ≤ base
    · simp only [hle, ↓reduceIte]
      have hmin : min (base + 2 ^ (depth + 1)) lim ≤ base := by omega
      rw [Finset.Ico_eq_empty_of_le hmin, Finset.filter_empty, Finset.card_empty]
    · simp only [hle, ↓reduceIte]
      rw [countBelow_spec f k depth base lim,
        countBelow_spec f k depth (base + 2 ^ depth) lim]
      by_cases hmid : lim ≤ base + 2 ^ depth
      · have h1 : min (base + 2 ^ depth) lim = lim := by omega
        have h2 : min (base + 2 ^ (depth + 1)) lim = lim := by
          rw [Nat.pow_succ]; omega
        have h3 : min (base + 2 ^ depth + 2 ^ depth) lim ≤ base + 2 ^ depth := by omega
        rw [h1, h2, Finset.Ico_eq_empty_of_le h3, Finset.filter_empty, Finset.card_empty, add_zero]
      · have h1 : min (base + 2 ^ depth) lim = base + 2 ^ depth := by omega
        have h2 : base + 2 ^ depth + 2 ^ depth = base + 2 ^ (depth + 1) := by
          rw [Nat.pow_succ]; omega
        rw [h1, h2]
        have hle1 : base ≤ base + 2 ^ depth := Nat.le_add_right _ _
        have hle2 : base + 2 ^ depth ≤ min (base + 2 ^ (depth + 1)) lim := by
          rw [Nat.pow_succ]; omega
        rw [← Finset.card_union_of_disjoint, ← Finset.filter_union,
          Finset.Ico_union_Ico_eq_Ico hle1 hle2]
        exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma strictMono_of_step_lt {f : ℕ → ℕ} {M : ℕ}
    (hstep : ∀ r, r + 1 < M → f r < f (r + 1)) :
    ∀ a b, a < b → b < M → f a < f b := by
  intro a b hab hb
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
  induction k with
  | zero => exact hstep a (by omega)
  | succ k ih =>
    exact lt_trans (ih (by omega) (by omega)) (hstep (a + k + 1) (by omega))

lemma attained_of_cert (d t : ℕ) (L : ℝ)
    (pTree invTree rankTree idxTree sfTree : BTree)
    (counts : List ℕ)
    (hInv : allBelow (fun i =>
      let v := pTree.get (d - 3) i
      decide (v < 2 ^ d ∧ invTree.get (d - 3) v = i)) d 0 (2 ^ d) = true)
    (hMono : allBelow (fun r =>
      decide (sfTree.get (d - 3) r < sfTree.get (d - 3) (r + 1))) d 0 (2 ^ d - 2) = true)
    (hFace : allBelow (fun i =>
      let r := rankTree.get (d - 3) i
      decide (r < 2 ^ d - 1 ∧
        idxTree.get (d - 3) r = i ∧
        sfTree.get (d - 3) r = faceCode d (pTree.get (d - 3) i) (pTree.get (d - 3) (i + 1))))
      d 0 (2 ^ d - 1) = true)
    (hCounts : (List.range (d + 1)).map (fun k =>
      countBelow (fun i => popcount d (pTree.get (d - 3) i ^^^ pTree.get (d - 3) (i + 1)))
        k d 0 (2 ^ d - 1)) = counts)
    (hSum : ∑ k ∈ Finset.range (d + 1), ((counts.getD k 0 : ℕ) : ℝ) * Real.sqrt k = L)
    (hBudget : budget d t = L) :
    attained d L := by
  have h1pow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hInv' : ∀ i, i < 2 ^ d →
      pTree.get (d - 3) i < 2 ^ d ∧ invTree.get (d - 3) (pTree.get (d - 3) i) = i := by
    intro i hi
    have h := allBelow_spec _ d 0 (2 ^ d) hInv i (Nat.zero_le _) (by simpa using hi) hi
    simpa only [decide_eq_true_eq] using h
  have hMono' : ∀ r, r + 1 < 2 ^ d - 1 →
      sfTree.get (d - 3) r < sfTree.get (d - 3) (r + 1) := by
    intro r hr
    have hlt : r < 2 ^ d - 2 := by omega
    have h := allBelow_spec _ d 0 (2 ^ d - 2) hMono r (Nat.zero_le _) (by omega) hlt
    simpa only [decide_eq_true_eq] using h
  have hFace' : ∀ i, i < 2 ^ d - 1 →
      rankTree.get (d - 3) i < 2 ^ d - 1 ∧
      idxTree.get (d - 3) (rankTree.get (d - 3) i) = i ∧
      sfTree.get (d - 3) (rankTree.get (d - 3) i) =
        faceCode d (pTree.get (d - 3) i) (pTree.get (d - 3) (i + 1)) := by
    intro i hi
    have h := allBelow_spec _ d 0 (2 ^ d - 1) hFace i (Nat.zero_le _) (by omega) hi
    simpa only [decide_eq_true_eq] using h
  let p : Fin ((2 ^ d - 1) + 1) → Vertex d := fun i => toVertex d (pTree.get (d - 3) i.val)
  have hp_inj : Function.Injective p := by
    intro a b hab
    have ha : a.val < 2 ^ d := by omega
    have hb : b.val < 2 ^ d := by omega
    have hva := (hInv' a.val ha).1
    have hvb := (hInv' b.val hb).1
    have hv_eq : pTree.get (d - 3) a.val = pTree.get (d - 3) b.val := by
      apply Nat.eq_of_testBit_eq
      intro r
      by_cases hr : r < d
      · exact congrArg (fun f : Vertex d => f ⟨r, hr⟩) hab
      · rw [testBit_eq_false_of_lt_pow hva (by omega), testBit_eq_false_of_lt_pow hvb (by omega)]
    have hval : a.val = b.val := by
      rw [← (hInv' a.val ha).2, ← (hInv' b.val hb).2, hv_eq]
    exact Fin.ext hval
  have hSimple : Simple p := by
    rw [simple_iff_injective_edgeFaces p hp_inj]
    intro i j hij
    have hi : i.val < 2 ^ d - 1 := i.isLt
    have hj : j.val < 2 ^ d - 1 := j.isLt
    have hfc :
        faceCode d (pTree.get (d - 3) i.val) (pTree.get (d - 3) (i.val + 1)) =
        faceCode d (pTree.get (d - 3) j.val) (pTree.get (d - 3) (j.val + 1)) :=
      faceCode_eq_of_face_eq
        (hInv' i.val (by omega)).1 (hInv' (i.val + 1) (by omega)).1
        (hInv' j.val (by omega)).1 (hInv' (j.val + 1) (by omega)).1
        hij
    have hfi := hFace' i.val hi
    have hfj := hFace' j.val hj
    have hsf_eq : sfTree.get (d - 3) (rankTree.get (d - 3) i.val) =
        sfTree.get (d - 3) (rankTree.get (d - 3) j.val) := by
      rw [hfi.2.2, hfj.2.2, hfc]
    have hrank_eq : rankTree.get (d - 3) i.val = rankTree.get (d - 3) j.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (strictMono_of_step_lt hMono' _ _ hlt hfj.1) hsf_eq
      · exact ne_of_gt (strictMono_of_step_lt hMono' _ _ hgt hfi.1) hsf_eq
    have hval : i.val = j.val := by
      rw [← hfi.2.1, ← hfj.2.1, hrank_eq]
    exact Fin.ext hval
  have hLen : euclideanLength p = L := by
    rw [euclideanLength_eq_sum_sqrt_dim]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun i : Fin (2 ^ d - 1) => dim (edgeFaces p i))
      (t := Finset.range (d + 1))]
    · rw [← hSum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < d + 1 := Finset.mem_range.mp hk
      have hcongr :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d - 1) => dim (edgeFaces p i) = k),
            Real.sqrt (dim (edgeFaces p i)) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 ^ d - 1) => dim (edgeFaces p i) = k),
            Real.sqrt k :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 2
      have hget : counts.getD k 0 =
          countBelow (fun i => popcount d (pTree.get (d - 3) i ^^^ pTree.get (d - 3) (i + 1)))
            k d 0 (2 ^ d - 1) := by
        rw [← hCounts, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hk_lt]
        rfl
      rw [hget, countBelow_spec]
      have hmin : min (0 + 2 ^ d) (2 ^ d - 1) = 2 ^ d - 1 := by omega
      rw [hmin]
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩, ?_⟩
        simpa [edgeFaces, p, dim_face_toVertex] using hi.2
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Ico] at hn
        refine ⟨⟨n, hn.1.2⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [edgeFaces, p, dim_face_toVertex] using hn.2⟩
    · intro i _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (dim_le _))
  refine ⟨2 ^ d - 1, p, by omega, hp_inj, hSimple, hLen, ?_⟩
  intro j q hq hqS
  rw [← hBudget]
  exact euclideanLength_le_budget q hq hqS t

def pTree5 : BTree :=
  node
  (node (leaf8 8 27 16 23 13 10 19 15) (leaf8 24 2 20 26 21 30 7 28))
  (node (leaf8 17 6 25 5 22 11 0 29) (leaf8 4 3 14 1 31 12 18 9))

def invTree5 : BTree :=
  node
  (node (leaf8 22 27 9 25 24 19 17 14) (leaf8 0 31 5 21 29 4 26 7))
  (node (leaf8 2 16 30 6 10 12 20 3) (leaf8 8 18 11 1 15 23 13 28))

def rankTree5 : BTree :=
  node
  (node (leaf8 12 4 2 21 1 17 25 16) (leaf8 20 14 8 10 5 19 23 7))
  (node (leaf8 15 30 24 11 27 3 26 18) (leaf8 0 6 9 29 13 28 22 0))

def idxTree5 : BTree :=
  node
  (node (leaf8 24 4 2 21 1 12 25 15) (leaf8 10 26 11 19 0 28 9 16))
  (node (leaf8 7 5 23 13 8 3 30 14) (leaf8 18 6 22 20 29 27 17 0))

def sfTree5 : BTree :=
  node
  (node (leaf8 224 232 240 352 368 372 418 432) (leaf8 464 480 496 612 616 620 704 736))
  (node (leaf8 744 802 804 806 832 837 864 868) (leaf8 897 899 928 930 960 961 992 0))

def pTree6 : BTree :=
  node
  (node
    (node (leaf8 47 26 55 56 38 8 31 49) (leaf8 22 42 25 36 15 33 46 29))
    (node (leaf8 3 58 13 59 16 41 28 2) (leaf8 37 62 21 14 52 1 63 6)))
  (node
    (node (leaf8 51 9 20 43 48 7 61 34) (leaf8 24 35 12 53 40 30 57 39))
    (node (leaf8 17 60 19 32 11 54 5 18) (leaf8 44 23 10 45 0 27 4 50)))

def invTree6 : BTree :=
  node
  (node
    (node (leaf8 60 29 23 16 62 54 31 37) (leaf8 5 33 58 52 42 18 27 12))
    (node (leaf8 20 48 55 50 34 26 8 57) (leaf8 40 10 1 61 22 15 45 6)))
  (node
    (node (leaf8 51 13 39 41 11 24 4 47) (leaf8 44 21 9 35 56 59 14 0))
    (node (leaf8 36 7 63 32 28 43 53 2) (leaf8 3 46 17 19 49 38 25 30)))

def rankTree6 : BTree :=
  node
  (node
    (node (leaf8 40 27 1 13 28 3 30 19) (leaf8 57 35 58 22 29 0 36 12))
    (node (leaf8 48 46 44 23 47 39 11 17) (leaf8 7 24 5 53 37 61 50 38)))
  (node
    (node (leaf8 52 8 62 6 45 54 16 51) (leaf8 55 31 49 10 43 20 14 42))
    (node (leaf8 26 32 33 21 59 34 2 60) (leaf8 56 9 18 25 4 15 41 0)))

def idxTree6 : BTree :=
  node
  (node
    (node (leaf8 13 2 54 5 60 26 35 24) (leaf8 33 57 43 22 15 3 46 61))
    (node (leaf8 38 23 58 7 45 51 11 19) (leaf8 25 59 48 1 4 12 6 41)))
  (node
    (node (leaf8 49 50 53 9 14 28 31 21) (leaf8 0 62 47 44 18 36 17 20))
    (node (leaf8 16 42 30 39 32 27 37 40) (leaf8 56 8 10 52 55 29 34 0)))

def sfTree6 : BTree :=
  node
  (node
    (node (leaf8 992 1008 1472 1480 1728 1732 1760 1764) (leaf8 1856 1858 1888 1920 1921 1952 1953 1984))
    (node (leaf8 2016 2496 2504 2512 2520 2752 2756 2768) (leaf8 2772 2880 2896 2898 2944 2945 2961 3008)))
  (node
    (node (leaf8 3024 3264 3268 3272 3276 3392 3394 3400) (leaf8 3402 3456 3457 3464 3465 3520 3528 3648))
    (node (leaf8 3650 3652 3654 3712 3713 3716 3717 3776) (leaf8 3780 3842 3904 3906 3968 3969 4032 0)))

def pTree7 : BTree :=
  node
  (node
    (node
      (node (leaf8 51 120 38 29 35 125 11 113) (leaf8 13 70 25 52 10 101 74 116))
      (node (leaf8 0 91 37 82 105 83 4 90) (leaf8 68 47 92 99 16 123 8 102)))
    (node
      (node (leaf8 60 64 61 72 49 46 89 45) (leaf8 34 109 80 127 65 28 33 26))
      (node (leaf8 100 122 1 84 75 63 67 76) (leaf8 27 124 7 114 14 88 2 53))))
  (node
    (node
      (node (leaf8 110 24 23 58 21 108 115 5) (leaf8 43 69 54 81 30 112 71 32))
      (node (leaf8 119 40 66 31 96 59 12 17) (leaf8 79 50 94 39 93 55 106 87)))
    (node
      (node (leaf8 57 118 107 18 104 3 62 85) (leaf8 56 97 20 98 15 48 95 42))
      (node (leaf8 77 22 9 111 86 44 103 19) (leaf8 126 41 6 73 36 121 78 117))))

def invTree7 : BTree :=
  node
  (node
    (node
      (node (leaf8 16 50 62 101 22 71 122 58) (leaf8 30 114 12 6 86 8 60 108))
      (node (leaf8 28 87 99 119 106 68 113 66) (leaf8 65 10 47 56 45 3 76 83)))
    (node
      (node (leaf8 79 46 40 4 124 18 2 91) (leaf8 81 121 111 72 117 39 37 25))
      (node (leaf8 109 36 89 0 11 63 74 93) (leaf8 104 96 67 85 32 34 102 53))))
  (node
    (node
      (node (leaf8 33 44 82 54 24 73 9 78) (leaf8 35 123 14 52 55 112 126 88))
      (node (leaf8 42 75 19 21 51 103 116 95) (leaf8 61 38 23 17 26 92 90 110)))
    (node
      (node (leaf8 84 105 107 27 48 13 31 118) (leaf8 100 20 94 98 69 41 64 115))
      (node (leaf8 77 7 59 70 15 127 97 80) (leaf8 1 125 49 29 57 5 120 43))))

def rankTree7 : BTree :=
  node
  (node
    (node
      (node (leaf8 40 64 25 33 65 105 113 119) (leaf8 38 66 11 32 88 16 34 94))
      (node (leaf8 54 125 106 26 23 47 62 5) (leaf8 76 93 37 90 77 92 84 53)))
    (node
      (node (leaf8 118 122 100 108 8 107 96 1) (leaf8 43 30 17 35 58 28 24 124))
      (node (leaf8 6 116 45 9 97 121 2 48) (leaf8 72 117 99 120 46 52 18 57))))
  (node
    (node
      (node (leaf8 104 0 12 15 110 10 103 13) (leaf8 85 91 71 42 86 20 69 49))
      (node (leaf8 67 73 59 126 56 19 3 63) (leaf8 123 79 111 115 74 61 31 87)))
    (node
      (node (leaf8 44 4 109 112 75 29 78 82) (leaf8 51 98 102 81 36 89 101 70))
      (node (leaf8 55 7 68 22 114 39 95 83) (leaf8 50 14 41 80 60 21 27 0))))

def idxTree7 : BTree :=
  node
  (node
    (node
      (node (leaf8 65 39 54 86 97 23 48 113) (leaf8 36 51 69 10 66 71 121 67))
      (node (leaf8 13 42 62 85 77 125 115 20) (leaf8 46 2 19 126 45 101 41 94)))
    (node
      (node (leaf8 11 3 14 43 108 26 8 117) (leaf8 0 122 75 40 96 50 60 21))
      (node (leaf8 55 79 120 104 61 31 16 112) (leaf8 84 63 44 82 124 93 22 87))))
  (node
    (node
      (node (leaf8 1 4 9 80 114 78 111 74) (leaf8 56 81 92 100 24 28 102 89))
      (node (leaf8 123 107 103 119 30 72 76 95) (leaf8 12 109 27 73 29 25 15 118)))
    (node
      (node (leaf8 38 52 105 58 34 110 106 70) (leaf8 64 5 18 37 35 98 68 90))
      (node (leaf8 99 6 116 91 49 57 32 7) (leaf8 59 53 33 88 47 17 83 0))))

def sfTree7 : BTree :=
  node
  (node
    (node
      (node (leaf8 1936 1952 1984 3712 3810 3904 3936 3968) (leaf8 4000 4032 4064 5776 5778 5889 6016 6032))
      (node (leaf8 6080 6096 7040 7048 7104 7112 7366 7489) (leaf8 7552 7556 7616 7620 7808 7810 7872 7874)))
    (node
      (node (leaf8 7936 7937 8000 8001 8064 8128 9604 9636) (leaf8 9648 10112 10128 10144 10160 10880 11016 11136))
      (node (leaf8 11144 11168 11176 11424 11520 11556 11648 11652) (leaf8 11680 11684 11904 11906 11936 11938 12032 12033))))
  (node
    (node
      (node (leaf8 12064 12065 12160 12192 13065 13184 13192 13200) (leaf8 13208 13568 13589 13696 13700 13712 13716 13842))
      (node (leaf8 13952 13954 13968 13970 14080 14081 14096 14097) (leaf8 14208 14224 14720 14724 14728 14732 14848 14851)))
    (node
      (node (leaf8 14857 14859 14976 14978 14984 14986 15104 15105) (leaf8 15112 15113 15232 15240 15488 15490 15492 15494))
      (node (leaf8 15616 15617 15620 15621 15744 15748 15872 15873) (leaf8 15874 15875 16000 16002 16128 16129 16256 0))))

def pTree8 : BTree :=
  node
  (node
    (node
      (node
        (node (leaf8 211 34 121 131 122 197 2 165) (leaf8 92 130 13 190 8 63 213 234))
        (node (leaf8 125 176 159 102 187 5 249 76) (leaf8 43 188 227 93 35 200 83 238)))
      (node
        (node (leaf8 33 223 37 95 168 118 209 186) (leaf8 36 201 114 45 241 156 163 110))
        (node (leaf8 139 60 192 21 126 205 22 129) (leaf8 191 120 149 124 170 113 171 88))))
    (node
      (node
        (node (leaf8 228 18 236 57 151 77 247 17) (leaf8 44 194 157 78 224 153 108 137))
        (node (leaf8 242 53 11 182 225 23 184 215) (leaf8 9 178 133 219 196 29 250 19)))
      (node
        (node (leaf8 216 134 24 71 164 79 232 15) (leaf8 229 146 73 189 82 185 75 49))
        (node (leaf8 172 218 175 0 173 50 132 235) (leaf8 117 72 231 148 41 70 123 20)))))
  (node
    (node
      (node
        (node (leaf8 174 91 167 80 107 246 193 28) (leaf8 195 14 255 128 111 52 251 84))
        (node (leaf8 99 141 54 233 55 40 210 46) (leaf8 85 226 31 104 158 81 42 87)))
      (node
        (node (leaf8 32 217 47 180 59 136 112 12) (leaf8 115 30 161 27 239 116 169 16))
        (node (leaf8 143 58 237 150 64 181 203 68) (leaf8 147 96 62 208 10 221 160 109))))
    (node
      (node
        (node (leaf8 144 119 154 244 142 243 69 162) (leaf8 220 98 245 6 177 67 140 66))
        (node (leaf8 145 127 166 97 254 4 183 94) (leaf8 3 248 51 198 89 206 61 214)))
      (node
        (node (leaf8 65 230 90 199 26 100 25 135) (leaf8 106 152 38 202 179 207 48 103))
        (node (leaf8 204 155 212 105 86 138 253 74) (leaf8 101 222 56 7 252 39 240 1)))))

def invTree8 : BTree :=
  node
  (node
    (node
      (node
        (node (leaf8 115 255 6 216 213 21 203 251) (leaf8 12 88 188 82 167 10 137 103))
        (node (leaf8 175 71 65 95 127 51 54 85) (leaf8 98 230 228 171 135 93 169 154)))
      (node
        (node (leaf8 160 32 1 28 40 34 234 253) (leaf8 149 124 158 24 72 43 151 162))
        (node (leaf8 238 111 117 218 141 81 146 148) (leaf8 250 67 177 164 49 222 186 13))))
    (node
      (node
        (node (leaf8 180 224 207 205 183 198 125 99) (leaf8 121 106 247 110 23 69 75 101))
        (node (leaf8 131 157 108 30 143 152 244 159) (leaf8 63 220 226 129 8 27 215 35)))
      (node
        (node (leaf8 185 211 201 144 229 248 19 239) (leaf8 155 243 232 132 78 191 47 140))
        (node (leaf8 166 61 42 168 173 120 37 193) (leaf8 57 2 4 126 59 16 52 209)))))
  (node
    (node
      (node
        (node (leaf8 139 55 9 3 118 90 97 231) (leaf8 165 79 245 48 206 145 196 176))
        (node (leaf8 192 208 105 184 123 58 179 68) (leaf8 233 77 194 241 45 74 156 18)))
      (node
        (node (leaf8 190 170 199 46 100 7 210 130) (leaf8 36 174 60 62 112 116 128 114))
        (node (leaf8 17 204 89 236 163 181 83 214) (leaf8 86 109 39 20 25 107 11 56))))
    (node
      (node
        (node (leaf8 50 134 73 136 92 5 219 227) (leaf8 29 41 235 182 240 53 221 237))
        (node (leaf8 187 38 150 0 242 14 223 87) (leaf8 96 161 113 91 200 189 249 33)))
      (node
        (node (leaf8 76 84 153 26 64 104 225 122) (leaf8 102 147 15 119 66 178 31 172))
        (node (leaf8 254 44 80 197 195 202 133 70) (leaf8 217 22 94 142 252 246 212 138)))))

def rankTree8 : BTree :=
  node
  (node
    (node
      (node
        (node (leaf8 214 22 241 237 137 138 93 238) (leaf8 178 70 107 112 4 197 17 78))
        (node (leaf8 147 3 239 177 133 247 110 32) (leaf8 74 31 135 65 198 80 131 151)))
      (node
        (node (leaf8 253 243 52 234 180 96 34 87) (leaf8 203 124 29 173 36 16 146 186))
        (node (leaf8 115 246 155 33 108 169 73 13) (leaf8 141 205 194 158 170 167 221 126))))
    (node
      (node
        (node (leaf8 229 252 156 99 166 121 187 9) (leaf8 207 30 154 100 49 227 185 56))
        (node (leaf8 140 12 129 21 230 102 41 179) (leaf8 122 6 27 1 163 192 193 142)))
      (node
        (node (leaf8 26 85 28 184 199 95 190 196) (leaf8 47 168 223 212 200 218 51 82))
        (node (leaf8 44 43 101 98 90 111 40 88) (leaf8 10 103 42 128 38 11 39 120)))))
  (node
    (node
      (node
        (node (leaf8 228 249 233 8 84 7 174 182) (leaf8 144 215 69 211 23 152 104 5))
        (node (leaf8 208 123 183 181 0 240 248 55) (leaf8 116 251 46 231 150 54 61 45)))
      (node
        (node (leaf8 236 232 79 71 106 235 58 68) (leaf8 35 136 119 224 81 176 118 89))
        (node (leaf8 109 162 57 157 225 67 72 159) (leaf8 219 25 209 165 160 62 145 250))))
    (node
      (node
        (node (leaf8 191 206 37 53 63 113 189 66) (leaf8 134 77 220 114 216 149 148 153))
        (node (leaf8 210 164 139 92 242 105 195 24) (leaf8 244 143 226 91 76 222 201 75)))
      (node
        (node (leaf8 94 127 83 175 64 60 86 204) (leaf8 217 132 202 50 59 254 19 97))
        (node (leaf8 20 18 130 15 172 48 117 2) (leaf8 125 188 14 245 171 161 213 0)))))

def idxTree8 : BTree :=
  node
  (node
    (node
      (node
        (node (leaf8 148 91 247 17 12 143 89 133) (leaf8 131 71 120 125 81 55 250 243))
        (node (leaf8 45 14 241 238 240 83 1 140) (leaf8 215 185 96 90 98 42 73 25)))
      (node
        (node (leaf8 23 51 38 168 44 194 124 126) (leaf8 118 86 122 113 112 159 154 104))
        (node (leaf8 245 76 235 110 34 195 157 151) (leaf8 79 178 166 236 229 158 189 196))))
    (node
      (node
        (node (leaf8 228 27 199 181 167 138 9 163) (leaf8 182 54 24 223 220 201 15 162))
        (node (leaf8 29 172 111 226 132 97 230 39) (leaf8 119 175 116 219 211 6 224 101)))
      (node
        (node (leaf8 37 239 115 67 75 114 85 121) (leaf8 142 213 164 10 52 176 22 117))
        (node (leaf8 11 197 203 48 152 246 174 170) (leaf8 127 69 88 145 41 248 63 225)))))
  (node
    (node
      (node
        (node (leaf8 123 82 242 30 233 20 200 26) (leaf8 169 4 5 210 80 56 95 217))
        (node (leaf8 136 190 46 16 206 205 156 31) (leaf8 141 207 74 50 66 179 59 183)))
      (node
        (node (leaf8 188 253 177 92 209 187 68 61) (leaf8 105 53 60 252 244 43 134 227))
        (node (leaf8 173 19 8 87 36 147 135 146) (leaf8 99 78 47 70 249 198 102 192))))
    (node
      (node
        (node (leaf8 93 94 58 214 103 13 28 100) (leaf8 108 222 234 40 231 57 193 72))
        (node (leaf8 144 186 208 139 107 254 0 137) (leaf8 204 232 109 184 202 62 221 106)))
      (node
        (node (leaf8 171 180 218 77 128 64 84 155) (leaf8 161 130 35 165 160 3 7 18))
        (node (leaf8 149 2 212 33 216 251 49 21) (leaf8 150 129 191 153 65 32 237 0)))))

def sfTree8 : BTree :=
  node
  (node
    (node
      (node
        (node (leaf8 7968 8128 12096 12176 14088 14144 14208 14272) (leaf8 15168 15616 15680 15682 15873 16001 16128 16192))
        (node (leaf8 16256 16320 20368 22304 22408 22432 23328 23332) (leaf8 23810 24096 24192 24193 24320 24352 24448 24480)))
      (node
        (node (leaf8 26376 27412 27536 27922 28048 28304 28416 28432) (leaf8 28544 28560 29572 30090 30344 30464 30472 30592))
        (node (leaf8 30600 31104 31106 31233 31237 31364 31488 31492) (leaf8 31616 31620 31744 31875 32000 32002 32128 32130))))
    (node
      (node
        (node (leaf8 32256 32257 32384 32385 32512 32640 36608 36656) (leaf8 36672 38656 38696 38720 38728 38752 38760 39716))
        (node (leaf8 39744 39780 40224 40258 40290 40448 40449 40480) (leaf8 40545 40704 40736 40768 40800 42752 42816 42824)))
      (node
        (node (leaf8 42832 43844 44288 44561 44608 44800 44816 44864) (leaf8 44880 45828 45832 45836 45900 46346 46408 46592))
        (node (leaf8 46600 46657 46848 46856 46912 46920 47360 47617) (leaf8 47620 47685 47872 47876 47936 47940 48192 48194)))))
  (node
    (node
      (node
        (node (leaf8 48384 48386 48448 48450 48640 48641 48704 48705) (leaf8 48896 48960 50944 50976 50992 51000 51984 52016))
        (node (leaf8 52482 52512 52514 52528 52736 52992 53008 53024) (leaf8 53040 54016 54028 54528 54568 54784 54824 55040)))
      (node
        (node (leaf8 55048 55072 55080 55556 55590 55808 55813 55841) (leaf8 56064 56068 56096 56100 56322 56353 56576 56578))
        (node (leaf8 56608 56610 56832 56833 56864 56865 57088 57120) (leaf8 58116 58632 58634 58897 58904 59136 59144 59152))))
    (node
      (node
        (node (leaf8 59160 59666 59668 59670 59909 59925 60160 60164) (leaf8 60176 60180 60418 60672 60674 60688 60690 60928))
        (node (leaf8 60929 60944 60945 61184 61200 61696 61698 61710) (leaf8 61953 61960 61961 62208 62212 62216 62220 62473)))
      (node
        (node (leaf8 62475 62720 62722 62728 62730 62976 62977 62984) (leaf8 62985 63232 63240 63488 63744 63746 63748 63750))
        (node (leaf8 64000 64001 64004 64005 64256 64260 64512 64513) (leaf8 64514 64515 64768 64770 65024 65025 65280 0)))))

def pTree9 : BTree :=
  node
  (node
    (node
      (node
        (node
          (node (leaf8 169 308 475 148 489 28 179 326) (leaf8 160 380 449 366 221 356 209 111))
          (node (leaf8 437 450 318 196 425 194 341 44) (leaf8 409 69 185 102 284 207 310 491)))
        (node
          (node (leaf8 340 27 372 7 345 36 329 39) (leaf8 472 143 314 227 406 237 3 312))
          (node (leaf8 151 300 202 377 5 218 279 242) (leaf8 93 400 247 41 405 14 465 230))))
      (node
        (node
          (node (leaf8 395 61 480 29 96 15 438 17) (leaf8 367 388 79 443 198 48 327 153))
          (node (leaf8 335 20 383 385 191 416 55 451) (leaf8 49 236 306 255 324 250 272 463)))
        (node
          (node (leaf8 161 110 304 174 85 258 479 112) (leaf8 392 239 259 234 16 331 84 403))
          (node (leaf8 316 241 333 128 125 267 246 282) (leaf8 233 260 107 134 368 271 164 286)))))
    (node
      (node
        (node
          (node (leaf8 176 75 496 261 482 53 264 177) (leaf8 492 273 188 266 124 389 26 37))
          (node (leaf8 448 51 474 21 462 165 24 481) (leaf8 86 315 65 270 211 8 254 299)))
        (node
          (node (leaf8 404 365 414 108 459 58 197 297) (leaf8 158 488 47 322 31 494 256 118))
          (node (leaf8 129 500 393 358 73 370 396 483) (leaf8 222 384 122 413 228 410 485 10))))
      (node
        (node
          (node (leaf8 495 154 455 57 278 509 275 510) (leaf8 99 390 92 441 470 293 466 309))
          (node (leaf8 155 229 82 508 18 476 195 373) (leaf8 141 120 311 203 288 243 344 139)))
        (node
          (node (leaf8 364 307 200 289 87 42 477 262) (leaf8 511 104 215 56 193 445 208 426))
          (node (leaf8 25 199 168 277 225 348 173 355) (leaf8 60 131 319 32 468 302 83 420))))))
  (node
    (node
      (node
        (node
          (node (leaf8 126 394 349 132 113 442 269 435) (leaf8 325 251 22 328 447 0 187 321))
          (node (leaf8 446 353 166 95 498 399 378 9) (leaf8 501 59 421 382 136 467 34 453)))
        (node
          (node (leaf8 274 505 334 249 418 212 507 33) (leaf8 346 253 342 235 30 226 283 357))
          (node (leaf8 248 265 231 285 98 457 6 411) (leaf8 80 63 240 268 434 217 162 376))))
      (node
        (node
          (node (leaf8 70 473 486 156 303 320 172 210) (leaf8 493 130 360 190 361 471 186 381))
          (node (leaf8 137 115 454 43 216 167 504 35) (leaf8 213 74 317 464 46 343 429 146)))
        (node
          (node (leaf8 13 338 444 363 12 359 219 305) (leaf8 220 292 171 352 149 114 175 72))
          (node (leaf8 150 257 62 461 402 205 52 387) (leaf8 78 369 94 433 109 391 50 77)))))
    (node
      (node
        (node
          (node (leaf8 422 105 502 45 192 371 40 135) (leaf8 337 54 204 123 263 180 490 189))
          (node (leaf8 456 103 140 419 336 142 245 11) (leaf8 412 91 430 64 506 38 460 121)))
        (node
          (node (leaf8 423 81 478 181 362 183 296 351) (leaf8 97 436 88 294 497 138 116 415))
          (node (leaf8 232 469 354 23 452 19 238 347) (leaf8 182 67 408 66 252 71 417 223))))
      (node
        (node
          (node (leaf8 295 244 339 206 290 159 68 147) (leaf8 106 157 291 144 379 2 301 386))
          (node (leaf8 375 133 499 76 163 280 484 313) (leaf8 487 152 503 4 427 332 184 287)))
        (node
          (node (leaf8 100 458 1 398 117 428 127 432) (leaf8 201 276 170 407 224 431 89 439))
          (node (leaf8 330 401 350 101 178 281 119 298) (leaf8 214 440 323 424 90 397 374 145))))))

def invTree9 : BTree :=
  node
  (node
    (node
      (node
        (node
          (node (leaf8 269 482 461 46 475 52 310 35) (leaf8 157 279 191 407 356 352 61 69))
          (node (leaf8 108 71 212 437 81 147 266 435) (leaf8 150 240 142 33 5 67 300 172)))
        (node
          (node (leaf8 251 295 286 343 37 143 413 39) (leaf8 390 59 229 339 23 387 348 170))
          (node (leaf8 77 88 382 145 374 133 393 86) (leaf8 235 195 165 281 248 65 370 313))))
      (node
        (node
          (node (leaf8 411 154 443 441 454 25 320 445) (leaf8 367 180 345 129 467 383 376 74))
          (node (leaf8 312 417 210 254 110 100 152 228) (leaf8 426 494 508 409 202 56 378 275)))
        (node
          (node (leaf8 68 424 308 200 480 499 27 401) (leaf8 233 385 456 122 163 380 97 15))
          (node (leaf8 103 260 365 337 430 484 175 502) (leaf8 217 415 186 395 140 116 256 486)))))
    (node
      (node
        (node
          (node (leaf8 115 176 329 249 259 465 123 391) (leaf8 284 336 429 223 402 216 405 41))
          (node (leaf8 459 511 351 455 3 364 368 48) (leaf8 473 79 193 208 323 457 168 453)))
        (node
          (node (leaf8 8 96 318 468 126 149 274 341) (leaf8 242 0 490 362 326 246 99 366))
          (node (leaf8 128 135 500 6 397 419 440 421) (leaf8 478 26 334 270 138 399 331 84))))
      (node
        (node
          (node (leaf8 388 236 21 214 19 166 76 241) (leaf8 226 488 50 219 394 373 451 29))
          (node (leaf8 238 14 327 156 293 344 504 234) (leaf8 340 317 53 358 360 12 184 447)))
        (node
          (node (leaf8 492 244 301 43 188 209 63 306) (leaf8 432 120 107 299 89 45 438 105))
          (node (leaf8 314 113 55 221 449 406 118 58) (leaf8 304 291 93 265 444 297 158 91))))))
  (node
    (node
      (node
        (node
          (node (leaf8 174 369 101 106 121 131 231 396) (leaf8 134 305 139 117 315 262 155 125))
          (node (leaf8 94 137 288 198 489 243 196 54) (leaf8 469 501 119 302 28 307 127 479)))
        (node
          (node (leaf8 220 227 452 458 361 205 427 448) (leaf8 422 167 503 159 49 462 253 324))
          (node (leaf8 98 359 90 225 1 207 30 218) (leaf8 47 471 42 153 112 346 18 250))))
      (node
        (node
          (node (leaf8 325 271 171 506 92 264 7 78) (leaf8 267 38 496 109 477 114 290 80))
          (node (leaf8 404 392 353 450 32 22 298 349) (leaf8 222 36 296 439 245 258 498 423)))
        (node
          (node (leaf8 363 273 434 247 13 303 179 357) (leaf8 330 332 420 355 224 161 11 72))
          (node (leaf8 124 377 181 389 34 215 510 464) (leaf8 319 51 278 460 9 335 283 82)))))
    (node
      (node
        (node
          (node (leaf8 185 83 463 375 73 141 201 381) (leaf8 104 178 257 64 182 509 483 277))
          (node (leaf8 57 497 372 111 160 60 44 491) (leaf8 442 24 189 311 408 187 162 431)))
        (node
          (node (leaf8 85 446 292 403 255 282 384 416) (leaf8 507 20 239 476 485 350 410 493))
          (node (leaf8 487 379 316 263 425 16 70 495) (leaf8 505 203 261 75 354 237 272 268))))
      (node
        (node
          (node (leaf8 144 10 17 87 436 287 338 194) (leaf8 400 309 481 164 414 371 148 95))
          (node (leaf8 347 62 206 285 252 433 204 333) (leaf8 40 321 146 2 213 230 418 102)))
        (node
          (node (leaf8 66 151 132 183 470 190 322 472) (leaf8 169 4 398 31 136 328 173 192))
          (node (leaf8 130 428 276 466 177 280 386 474) (leaf8 342 289 412 294 211 197 199 232))))))

def rankTree9 : BTree :=
  node
  (node
    (node
      (node
        (node
          (node (leaf8 279 100 177 261 480 28 479 423) (leaf8 405 41 32 315 332 319 43 399))
          (node (leaf8 11 138 498 213 206 275 244 317) (leaf8 404 135 75 249 378 495 69 50)))
        (node
          (node (leaf8 175 222 225 192 259 210 217 510) (leaf8 180 318 392 229 255 93 160 306))
          (node (leaf8 336 425 314 256 74 366 421 29) (leaf8 365 203 72 339 277 416 159 214))))
      (node
        (node
          (node (leaf8 324 410 506 14 4 331 289 264) (leaf8 85 359 477 262 112 239 413 385))
          (node (leaf8 183 205 146 169 151 274 473 463) (leaf8 65 414 368 338 349 436 76 219)))
        (node
          (node (leaf8 51 193 283 132 179 67 308 488) (leaf8 202 445 431 126 182 150 353 31))
          (node (leaf8 367 341 363 139 235 507 447 469) (leaf8 448 221 89 482 23 294 333 301)))))
    (node
      (node
        (node
          (node (leaf8 131 337 109 80 389 163 330 190) (leaf8 141 299 323 234 494 285 0 418))
          (node (leaf8 467 432 373 401 207 40 492 328) (leaf8 212 248 174 409 60 114 383 49)))
        (node
          (node (leaf8 124 104 466 291 460 147 443 327) (leaf8 238 356 211 187 462 94 232 116))
          (node (leaf8 228 16 99 155 161 145 8 166) (leaf8 194 496 429 247 265 24 456 420))))
      (node
        (node
          (node (leaf8 231 189 509 154 87 96 92 282) (leaf8 419 395 422 9 103 118 82 302))
          (node (leaf8 19 33 304 454 369 152 325 490) (leaf8 107 176 505 438 379 297 377 427)))
        (node
          (node (leaf8 2 500 430 233 15 487 63 125) (leaf8 276 48 98 120 258 215 250 311))
          (node (leaf8 71 6 343 472 345 461 370 197) (leaf8 47 340 149 471 129 260 486 398))))))
  (node
    (node
      (node
        (node
          (node (leaf8 476 57 391 105 362 35 45 115) (leaf8 350 90 191 119 351 38 497 148))
          (node (leaf8 77 355 123 300 17 111 226 503) (leaf8 371 284 64 484 185 458 426 56)))
        (node
          (node (leaf8 86 37 329 186 236 158 397 252) (leaf8 293 298 346 108 136 493 20 281))
          (node (leaf8 459 453 499 267 296 372 278 360) (leaf8 5 52 502 44 208 12 396 167))))
      (node
        (node
          (node (leaf8 287 1 251 312 7 442 18 173) (leaf8 223 433 386 390 46 216 357 475))
          (node (leaf8 127 320 449 101 22 199 402 113) (leaf8 26 240 91 508 245 130 172 25)))
        (node
          (node (leaf8 196 95 59 200 204 342 437 450) (leaf8 489 270 361 478 79 66 78 70))
          (node (leaf8 272 170 470 3 198 122 326 364) (leaf8 171 156 457 406 435 316 21 439)))))
    (node
      (node
        (node
          (node (leaf8 374 288 403 88 313 184 27 384) (leaf8 201 128 34 257 310 195 181 230))
          (node (leaf8 307 83 157 102 412 13 144 273) (leaf8 354 481 452 334 407 434 321 415)))
        (node
          (node (leaf8 483 271 209 417 411 286 10 168) (leaf8 382 446 263 58 254 143 441 242))
          (node (leaf8 165 36 227 376 387 140 322 451) (leaf8 106 400 394 42 39 424 266 491))))
      (node
        (node
          (node (leaf8 380 292 280 444 344 61 54 121) (leaf8 117 348 309 440 243 153 30 110))
          (node (leaf8 464 237 352 97 335 137 68 73) (leaf8 268 224 468 305 81 474 290 253)))
        (node
          (node (leaf8 303 358 269 501 393 381 375 246) (leaf8 408 347 164 241 178 485 455 142))
          (node (leaf8 62 53 162 55 295 218 188 504) (leaf8 220 133 84 465 388 134 428 0))))))

def idxTree9 : BTree :=
  node
  (node
    (node
      (node
        (node
          (node (leaf8 142 321 224 371 68 312 241 324) (leaf8 182 203 422 16 317 405 67 228))
          (node (leaf8 177 276 326 208 302 382 340 124) (leaf8 189 351 344 390 5 55 462 111)))
        (node
          (node (leaf8 10 209 394 261 433 289 269 444) (leaf8 149 9 443 14 315 262 332 248))
          (node (leaf8 233 159 31 96 313 497 454 499) (leaf8 287 257 427 354 156 453 496 230))))
      (node
        (node
          (node (leaf8 282 88 365 101 470 30 367 240) (leaf8 58 471 52 26 94 272 366 364))
          (node (leaf8 131 476 206 401 506 72 288 196) (leaf8 387 122 265 346 198 45 173 353)))
        (node
          (node (leaf8 197 467 234 178 1 339 403 204) (leaf8 161 259 440 216 299 130 463 277))
          (node (leaf8 76 343 157 263 175 456 205 267) (leaf8 235 455 373 274 160 231 107 336)))))
    (node
      (node
        (node
          (node (leaf8 393 252 349 128 99 505 509 25) (leaf8 300 469 17 115 437 136 495 429))
          (node (leaf8 406 181 82 165 271 250 109 84) (leaf8 213 461 195 179 377 402 293 62)))
        (node
          (node (leaf8 46 180 498 133 490 432 183 319) (leaf8 423 83 369 376 350 327 154 32))
          (node (leaf8 217 2 492 100 40 398 108 80) (leaf8 389 284 291 171 502 193 135 266))))
      (node
        (node
          (node (leaf8 35 97 184 397 352 247 372 341) (leaf8 355 392 104 57 356 81 20 148))
          (node (leaf8 316 418 37 170 152 19 63 237) (leaf8 333 38 501 95 504 121 33 328)))
        (node
          (node (leaf8 473 34 278 434 176 43 399 192) (leaf8 174 227 139 116 292 465 168 77))
          (node (leaf8 345 491 431 460 22 348 487 187) (leaf8 153 27 238 322 295 479 428 44))))))
  (node
    (node
      (node
        (node
          (node (leaf8 51 395 236 36 253 3 75 426) (leaf8 71 188 446 307 472 482 361 417))
          (node (leaf8 368 407 85 21 232 60 310 0) (leaf8 450 303 199 98 281 141 421 320)))
        (node
          (node (leaf8 385 70 478 163 449 296 125 500) (leaf8 308 221 297 137 275 127 207 480))
          (node (leaf8 210 475 47 400 102 458 396 239) (leaf8 323 388 50 11 381 23 41 13))))
      (node
        (node
          (node (leaf8 337 414 438 138 64 214 374 167) (leaf8 151 290 134 69 12 126 411 468))
          (node (leaf8 48 129 91 59 249 113 357 242) (leaf8 452 244 298 489 457 92 264 268)))
        (node
          (node (leaf8 466 110 408 273 169 334 481 73) (leaf8 311 362 260 114 375 56 53 112))
          (node (leaf8 90 212 246 280 309 146 384 486) (leaf8 435 222 28 220 448 485 424 158)))))
    (node
      (node
        (node
          (node (leaf8 391 79 330 436 508 132 331 258) (leaf8 42 484 442 201 318 294 255 15))
          (node (leaf8 441 147 342 386 24 8 379 412) (leaf8 488 155 65 420 404 78 89 415)))
        (node
          (node (leaf8 61 419 143 200 191 54 202 7) (leaf8 445 49 286 223 510 186 226 106))
          (node (leaf8 145 329 413 380 93 358 219 383) (leaf8 459 430 325 166 451 105 425 118))))
      (node
        (node
          (node (leaf8 120 338 359 439 410 305 211 494) (leaf8 190 378 285 304 164 245 172 87))
          (node (leaf8 464 507 162 144 474 119 370 251) (leaf8 243 86 477 335 256 74 363 6)))
        (node
          (node (leaf8 4 409 123 416 283 493 254 229) (leaf8 103 360 215 447 150 301 140 29))
          (node (leaf8 185 270 18 306 225 483 314 279) (leaf8 503 218 66 117 347 194 39 0))))))

def sfTree9 : BTree :=
  node
  (node
    (node
      (node
        (node
          (node (leaf8 32256 32704 48928 49024 56832 56848 56960 57088) (leaf8 57216 57232 61192 61312 63104 63108 64000 64002))
          (node (leaf8 64384 64386 64640 64641 64769 65024 65152 65280) (leaf8 65408 81408 81472 89600 89616 89680 89856 89872)))
        (node
          (node (leaf8 89920 93760 93768 93960 94016 94024 95744 95812) (leaf8 96768 97088 97344 97345 97536 97537 97601 97792))
          (node (leaf8 97856 98048 98112 106016 106032 106256 110080 110112) (leaf8 110336 110344 110368 110376 112128 112132 112384 112388))))
      (node
        (node
          (node (leaf8 112420 113184 113186 113410 113440 113442 113664 113665) (leaf8 113697 113953 114176 114208 114432 114464 118280 118288))
          (node (leaf8 118528 118536 118544 120324 120576 120580 120592 120596) (leaf8 121344 121346 121362 121616 121618 121857 122112 122128)))
        (node
          (node (leaf8 122129 122368 122384 122624 122640 124424 124672 124676) (leaf8 124684 125440 125442 125448 125450 125696 125698 125706))
          (node (leaf8 125952 125953 125960 126209 126464 126472 126720 126728) (leaf8 127488 127490 127492 127494 127748 127750 128000 128001)))))
    (node
      (node
        (node
          (node (leaf8 128004 128260 128261 128512 128516 128768 128772 129025) (leaf8 129026 129280 129282 129536 129538 129792 129794 130048))
          (node (leaf8 130049 130304 130305 130560 130816 146976 147008 147104) (leaf8 147136 155136 155152 155200 155216 155264 155344 159424)))
        (node
          (node (leaf8 161280 161344 161348 162304 162434 162496 162498 162880) (leaf8 162881 162945 163328 163392 163456 163520 171520 171536))
          (node (leaf8 171568 171664 171680 175616 175752 175784 177664 177668) (leaf8 177696 177792 177824 178690 178722 178818 178848 179200))))
      (node
        (node
          (node (leaf8 179201 179232 179328 179360 179712 179744 179840 179872) (leaf8 183816 183824 183944 183952 185860 185876 185984 185988))
          (node (leaf8 186000 186004 186880 186882 186898 187008 187010 187024) (leaf8 187026 187393 187409 187521 187536 187904 187920 188032)))
        (node
          (node (leaf8 188048 189956 189960 190978 191104 191106 191112 191114) (leaf8 191488 191489 191496 191497 191616 191617 191624 192000))
          (node (leaf8 192008 192128 192136 193026 193028 193030 193152 193156) (leaf8 193537 193540 193664 193668 194048 194052 194176 194180))))))
  (node
    (node
      (node
        (node
          (node (leaf8 194561 194563 194689 195072 195074 195200 195202 195584) (leaf8 195585 195712 195713 196096 196224 204288 204320 204368))
          (node (leaf8 208384 208392 208416 208448 208488 210436 211458 211488) (leaf8 211522 211552 211554 212000 212001 212480 212512 212544)))
        (node
          (node (leaf8 212576 216592 216600 216648 216656 216664 218628 218640) (leaf8 218688 218704 218708 219664 219730 220176 220177 220224))
          (node (leaf8 220240 220672 220688 220736 220752 222720 222724 222728) (leaf8 222732 222784 222792 222796 223746 223752 223754 223808))))
      (node
        (node
          (node (leaf8 223810 223816 223818 224264 224265 224321 224768 224776) (leaf8 224832 224840 225792 225798 225860 226308 226368 226816))
          (node (leaf8 226820 226880 226884 227329 227331 227393 227395 227840) (leaf8 227842 227904 227906 228352 228353 228416 228417 228864)))
        (node
          (node (leaf8 228928 232976 232984 232992 233000 233016 235008 235012) (leaf8 235024 235040 235056 236032 236034 236048 236050 236080))
          (node (leaf8 236082 236560 236577 236593 237056 237072 237088 237104) (leaf8 239108 239112 239116 239136 239140 239148 240160 240170)))))
    (node
      (node
        (node
          (node (leaf8 240641 240649 240680 241152 241160 241184 241192 242180) (leaf8 242210 242212 242688 242692 242720 242721 242724 242725))
          (node (leaf8 243200 243204 243232 243236 243713 243744 243745 243746) (leaf8 244224 244226 244256 244258 244736 244737 244768 244769)))
        (node
          (node (leaf8 245248 245280 248320 248322 248330 248338 248344 248832) (leaf8 248833 248840 249344 249352 249360 249368 250368 250370))
          (node (leaf8 250386 250880 250884 250885 250896 250897 251392 251396) (leaf8 251408 251412 251904 251905 251906 251907 251920 251922))))
      (node
        (node
          (node (leaf8 252416 252418 252432 252434 252928 252929 252944 252945) (leaf8 253440 253456 254466 254472 254474 254476 254478 254977))
          (node (leaf8 254981 254984 254988 255488 255492 255496 255500 256000) (leaf8 256001 256003 256008 256009 256010 256011 256512 256514)))
        (node
          (node (leaf8 256520 256522 257024 257025 257032 257033 257536 257544) (leaf8 258048 258052 258053 258055 258560 258562 258564 258566))
          (node (leaf8 259072 259073 259076 259077 259584 259588 260096 260097) (leaf8 260098 260099 260608 260610 261120 261121 261632 0))))))


lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma sqrt_nine : Real.sqrt 9 = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma attained_5 : attained 5 (Real.sqrt 5 + 20 + 20 * Real.sqrt 3) := by
  refine attained_of_cert 5 3 (Real.sqrt 5 + 20 + 20 * Real.sqrt 3)
    pTree5 invTree5 rankTree5 idxTree5 sfTree5 [0, 0, 0, 20, 10, 1]
    (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add,
      one_mul, sqrt_four]
    ring
  · unfold budget extra
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose, sqrt_four]
    ring

lemma attained_6 : attained 6 (Real.sqrt 6 + 12 * Real.sqrt 5 + 100) := by
  refine attained_of_cert 6 4 (Real.sqrt 6 + 12 * Real.sqrt 5 + 100)
    pTree6 invTree6 rankTree6 idxTree6 sfTree6 [0, 0, 0, 0, 50, 12, 1]
    (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add,
      one_mul, sqrt_four]
    ring
  · unfold budget extra
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose, sqrt_four]
    ring

lemma attained_7 : attained 7 (Real.sqrt 7 + 14 * Real.sqrt 6 + 84 * Real.sqrt 5 + 56) := by
  refine attained_of_cert 7 4 (Real.sqrt 7 + 14 * Real.sqrt 6 + 84 * Real.sqrt 5 + 56)
    pTree7 invTree7 rankTree7 idxTree7 sfTree7 [0, 0, 0, 0, 28, 84, 14, 1]
    (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add,
      one_mul, sqrt_four]
    ring
  · unfold budget extra
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose, sqrt_four]
    ring

lemma attained_8 :
    attained 8 (Real.sqrt 8 + 16 * Real.sqrt 7 + 112 * Real.sqrt 6 + 126 * Real.sqrt 5) := by
  refine attained_of_cert 8 5
    (Real.sqrt 8 + 16 * Real.sqrt 7 + 112 * Real.sqrt 6 + 126 * Real.sqrt 5)
    pTree8 invTree8 rankTree8 idxTree8 sfTree8 [0, 0, 0, 0, 0, 126, 112, 16, 1]
    (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add,
      one_mul]
    ring
  · unfold budget extra
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose]
    ring

lemma attained_9 :
    attained 9 (3 + 18 * Real.sqrt 8 + 144 * Real.sqrt 7 + 348 * Real.sqrt 6) := by
  refine attained_of_cert 9 6
    (3 + 18 * Real.sqrt 8 + 144 * Real.sqrt 7 + 348 * Real.sqrt 6)
    pTree9 invTree9 rankTree9 idxTree9 sfTree9 [0, 0, 0, 0, 0, 0, 348, 144, 18, 1]
    (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add,
      one_mul, sqrt_nine]
    ring
  · unfold budget extra
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose, sqrt_nine]
    ring

end BTreeCertificates

end MO297911

theorem OMA.solution : type_of% @OMA.S_mo_297911.main := by
  exact ⟨
    fun _ _ p hp => MO297911.simple_iff_injective_edgeFaces p hp,
    fun _ _ p hp hS t => MO297911.euclideanLength_le_budget p hp hS t,
    fun d n x => MO297911.bestTail_correct d n x,
    fun d => MO297911.exists_binomial_spectrum_path d,
    MO297911.attained_5,
    MO297911.attained_6,
    MO297911.attained_7,
    MO297911.attained_8,
    MO297911.attained_9⟩
