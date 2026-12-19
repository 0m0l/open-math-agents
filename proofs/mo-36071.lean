import OMAStatements.S_mo_36071

namespace OMA.S_mo_36071

open Finset Equiv

lemma memP {M : ℕ} {s : Finset (Fin M)} {h : Deck M} :
    h ∈ permsOfFinset s ↔ ∀ x, h x ≠ x → x ∈ s := by
  exact mem_perms_of_finset_iff

lemma fix_of_not_mem {M : ℕ} {s : Finset (Fin M)} {h : Deck M} (hh : h ∈ permsOfFinset s)
    {x : Fin M} (hx : x ∉ s) : h x = x := by
  by_contra hc; exact hx ((memP.1 hh) x hc)

lemma swap_mul_memP {M : ℕ} {s : Finset (Fin M)} {h : Deck M} (hh : h ∈ permsOfFinset s)
    {z y : Fin M} (hz : z ∈ s) (hy : y ∈ s) : swap z y * h ∈ permsOfFinset s := by
  rw [memP] at *
  intro x hx
  by_cases hhx : h x = x
  · rw [Perm.mul_apply, hhx] at hx
    by_contra hxs
    have h1 : x ≠ z := fun e => hxs (e ▸ hz)
    have h2 : x ≠ y := fun e => hxs (e ▸ hy)
    exact hx (swap_apply_of_ne_of_ne h1 h2)
  · exact hh x hhx

def N {M : ℕ} (s : Finset (Fin M)) (z y : Fin M) : ℕ :=
  ((permsOfFinset s).filter (fun h => h z = y)).card

lemma N_out {M : ℕ} (s : Finset (Fin M)) (z y : Fin M) (hy : y ∉ s) :
    N s z y = if z = y then (s.card).factorial else 0 := by
  unfold N
  split_ifs with hzy
  · subst hzy
    rw [Finset.filter_true_of_mem, card_perms_of_finset]
    intro h hh; exact fix_of_not_mem hh hy
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh e
    have := fix_of_not_mem hh hy
    exact hzy (h.injective (e.trans this.symm))

lemma N_in {M : ℕ} (s : Finset (Fin M)) (z y : Fin M) (hy : y ∈ s) :
    N s z y = if z ∈ s then (s.card - 1).factorial else 0 := by
  unfold N
  split_ifs with hz
  · have e1 : ((permsOfFinset s).filter (fun h => h z = z)) = permsOfFinset (s.erase z) := by
      ext h
      simp only [Finset.mem_filter, memP, Finset.mem_erase]
      constructor
      · rintro ⟨H, hzz⟩ x hx
        exact ⟨fun e => hx (e ▸ hzz), H x hx⟩
      · intro H
        refine ⟨fun x hx => (H x hx).2, ?_⟩
        by_contra hc; exact (H z hc).1 rfl
    have e2 : ((permsOfFinset s).filter (fun h => h z = y)).card =
        ((permsOfFinset s).filter (fun h => h z = z)).card := by
      apply Finset.card_nbij' (fun h => swap z y * h) (fun h => swap z y * h)
      · intro h hh
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hh ⊢
        refine ⟨swap_mul_memP hh.1 hz hy, ?_⟩
        rw [Perm.mul_apply, hh.2, swap_apply_right]
      · intro h hh
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hh ⊢
        refine ⟨swap_mul_memP hh.1 hz hy, ?_⟩
        rw [Perm.mul_apply, hh.2, swap_apply_left]
      · intro h _; simp [← mul_assoc]
      · intro h _; simp [← mul_assoc]
    rw [e2, e1, card_perms_of_finset, Finset.card_erase_of_mem hz]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh e
    rw [fix_of_not_mem hh hz] at e
    exact hz (e ▸ hy)

def D {M : ℕ} (q : Histogram M) (x y : Fin M) : ℕ := ∑ g, if g x = y then q g else 0

lemma D_adv_nat {M : ℕ} (s : Finset (Fin M)) (q : Histogram M) (x y : Fin M) :
    D (advance s q) x y = ∑ f, q f * N s (f x) y := by
  unfold D advance N
  have h1 : ∀ g : Deck M, (if g x = y then ∑ h ∈ permsOfFinset s, q (h⁻¹ * g) else 0) =
      ∑ h ∈ permsOfFinset s, (if g x = y then q (h⁻¹ * g) else 0) := by
    intro g; split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ h : Deck M, (∑ g : Deck M, if g x = y then q (h⁻¹ * g) else 0) =
      ∑ f : Deck M, if h (f x) = y then q f else 0 := by
    intro h
    rw [← _root_.Equiv.sum_comp (Equiv.mulLeft h)]
    simp [Perm.mul_apply]
  rw [Finset.sum_congr rfl (fun h _ => h2 h), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

lemma mass_adv {M : ℕ} (s : Finset (Fin M)) (q : Histogram M) :
    mass (advance s q) = (s.card).factorial * mass q := by
  unfold mass advance
  rw [Finset.sum_comm]
  have : ∀ h : Deck M, (∑ g : Deck M, q (h⁻¹ * g)) = ∑ g, q g := by
    intro h; exact _root_.Equiv.sum_comp (Equiv.mulLeft h⁻¹) q
  rw [Finset.sum_congr rfl (fun h _ => this h), Finset.sum_const, card_perms_of_finset,
    smul_eq_mul]

def avg {M : ℕ} (s : Finset (Fin M)) (w : Fin M → ℚ) : Fin M → ℚ :=
  fun y => if y ∈ s then (∑ z ∈ s, w z) / s.card else w y

def avgs {M : ℕ} : List (Finset (Fin M)) → (Fin M → ℚ) → (Fin M → ℚ)
  | [], w => w
  | s :: ss, w => avg s (avgs ss w)

lemma D_adv {M : ℕ} (s : Finset (Fin M)) (q : Histogram M) (x y : Fin M) :
    (D (advance s q) x y : ℚ) = (s.card).factorial * avg s (fun z => (D q x z : ℚ)) y := by
  rw [D_adv_nat]
  unfold avg
  by_cases hy : y ∈ s
  · rw [if_pos hy]
    have hc : s.card ≠ 0 := Finset.card_ne_zero.2 ⟨y, hy⟩
    have e1 : (∑ f, q f * N s (f x) y) = (s.card - 1).factorial * ∑ z ∈ s, D q x z := by
      unfold D
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [N_in s _ y hy]
      simp only [Finset.sum_ite_eq, ]
      split_ifs <;> ring
    rw [e1]
    push_cast
    rw [← Nat.mul_factorial_pred hc]
    push_cast
    have : (s.card : ℚ) ≠ 0 := by exact_mod_cast hc
    field_simp
  · rw [if_neg hy]
    unfold D
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [N_out s _ y hy]
    split_ifs <;> push_cast <;> ring

lemma D_start {M : ℕ} (x y : Fin M) : D (start M) x y = if x = y then 1 else 0 := by
  unfold D start
  rw [Finset.sum_eq_single (1 : Deck M)]
  · simp
  · intro g _ hg; simp [hg]
  · simp

lemma mass_start (M : ℕ) : mass (start M) = 1 := by
  unfold mass start
  simp

lemma mass_law_pos {M : ℕ} (ss : List (Finset (Fin M))) : 0 < mass (law ss) := by
  induction ss with
  | nil => simp [law, mass_start]
  | cons s ss ih => rw [law, mass_adv]; exact Nat.mul_pos (Nat.factorial_pos _) ih

lemma avg_smul {M : ℕ} (s : Finset (Fin M)) (c : ℚ) (w : Fin M → ℚ) (y : Fin M) :
    avg s (fun z => c * w z) y = c * avg s w y := by
  unfold avg
  split_ifs
  · rw [← Finset.mul_sum]; ring
  · rfl

lemma D_law {M : ℕ} (ss : List (Finset (Fin M))) (x y : Fin M) :
    (D (law ss) x y : ℚ) = (mass (law ss) : ℚ) * avgs ss (fun z => if z = x then 1 else 0) y := by
  induction ss generalizing y with
  | nil =>
    simp only [law, D_start, mass_start, avgs]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  | cons s ss ih =>
    simp only [law, avgs]
    rw [D_adv, mass_adv]
    have : (fun z => (D (law ss) x z : ℚ)) =
        fun z => (mass (law ss) : ℚ) * avgs ss (fun z => if z = x then 1 else 0) z := by
      funext z; exact ih z
    rw [this, avg_smul]
    push_cast; ring

lemma bridge {M : ℕ} (hM : 0 < M) (ss : List (Finset (Fin M)))
    (h : ∀ w, avgs ss w = avg Finset.univ w) : balanced 1 (law ss) := by
  intro a b _ _
  have hf : fiber (law ss) a b = D (law ss) (a 0) (b 0) := by
    unfold fiber D
    apply Finset.sum_congr rfl
    intro g _
    simp [Fin.forall_fin_one]
  rw [hf, Nat.descFactorial_one]
  have := D_law ss (a 0) (b 0)
  rw [h] at this
  unfold avg at this
  simp only [Finset.mem_univ, if_true, Finset.sum_ite_eq', Finset.card_univ,
    Fintype.card_fin] at this
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ((M * D (law ss) (a 0) (b 0) : ℕ) : ℚ) = (mass (law ss) : ℚ) := by
    push_cast; rw [this]; field_simp
  exact_mod_cast this

lemma avgs_append {M : ℕ} (l1 l2 : List (Finset (Fin M))) (w : Fin M → ℚ) :
    avgs (l1 ++ l2) w = avgs l1 (avgs l2 w) := by
  induction l1 with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, avgs, ih]

lemma avgs_flatMap {M : ℕ} {ι : Type} (L : List ι) (f : ι → List (Finset (Fin M)))
    (g : ι → Finset (Fin M)) (hfg : ∀ i w, avgs (f i) w = avg (g i) w) (w : Fin M → ℚ) :
    avgs (L.flatMap f) w = avgs (L.map g) w := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [List.flatMap_cons, avgs_append, ih, List.map_cons, avgs, hfg]

lemma avgs_disj {M : ℕ} {ι : Type} (R : ι → Finset (Fin M))
    (hd : ∀ i k, i ≠ k → Disjoint (R i) (R k)) (w : Fin M → ℚ) (L : List ι) (hL : L.Nodup) :
    (∀ i ∈ L, ∀ y ∈ R i, avgs (L.map R) w y = (∑ z ∈ R i, w z) / (R i).card) ∧
    (∀ y, (∀ i ∈ L, y ∉ R i) → avgs (L.map R) w y = w y) := by
  induction L with
  | nil => exact ⟨fun i hi => by simp at hi, fun y _ => rfl⟩
  | cons k L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨ih1, ih2⟩ := ih hL.2
    have hw' : ∀ z ∈ R k, avgs (L.map R) w z = w z := by
      intro z hz
      apply ih2
      intro i hi hzi
      have hik : i ≠ k := fun e => hL.1 (e ▸ hi)
      exact Finset.disjoint_left.1 (hd i k hik) hzi hz
    simp only [List.map_cons, avgs]
    refine ⟨?_, ?_⟩
    · intro i hi y hy
      rcases List.mem_cons.1 hi with rfl | hi
      · unfold avg; rw [if_pos hy, Finset.sum_congr rfl hw']
      · have hik : i ≠ k := fun e => hL.1 (e ▸ hi)
        have hyk : y ∉ R k := Finset.disjoint_left.1 (hd i k hik) hy
        unfold avg; rw [if_neg hyk]; exact ih1 i hi y hy
    · intro y hy
      unfold avg
      rw [if_neg (hy k List.mem_cons_self)]
      exact ih2 y (fun i hi => hy i (List.mem_cons_of_mem _ hi))

def Rw {M a b : ℕ} (e : Fin a × Fin b → Fin M) (i : Fin a) : Finset (Fin M) :=
  Finset.univ.image (fun j => e (i, j))

def Cl {M a b : ℕ} (e : Fin a × Fin b → Fin M) (j : Fin b) : Finset (Fin M) :=
  Finset.univ.image (fun i => e (i, j))

lemma grid {M a b : ℕ} (e : Fin a × Fin b → Fin M) (he : Function.Injective e)
    (w : Fin M → ℚ) :
    avgs ((List.finRange b).map (Cl e) ++ (List.finRange a).map (Rw e)) w =
      avg (Finset.univ.image e) w := by
  rw [avgs_append]
  have hR : ∀ i k, i ≠ k → Disjoint (Rw e i) (Rw e k) := by
    intro i k hik
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Rw, Finset.mem_image, Finset.mem_univ, true_and] at hz hz'
    obtain ⟨j, rfl⟩ := hz; obtain ⟨j', hj'⟩ := hz'
    exact hik (Prod.ext_iff.1 (he hj')).1.symm
  have hC : ∀ i k, i ≠ k → Disjoint (Cl e i) (Cl e k) := by
    intro i k hik
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Cl, Finset.mem_image, Finset.mem_univ, true_and] at hz hz'
    obtain ⟨j, rfl⟩ := hz; obtain ⟨j', hj'⟩ := hz'
    exact hik (Prod.ext_iff.1 (he hj')).2.symm
  have hinjR : ∀ i, Function.Injective (fun j => e (i, j)) := by
    intro i j j' h; exact (Prod.ext_iff.1 (he h)).2
  have hinjC : ∀ j, Function.Injective (fun i => e (i, j)) := by
    intro j i i' h; exact (Prod.ext_iff.1 (he h)).1
  obtain ⟨R1, R2⟩ := avgs_disj (Rw e) hR w (List.finRange a) (List.nodup_finRange a)
  set w1 := avgs ((List.finRange a).map (Rw e)) w
  obtain ⟨C1, C2⟩ := avgs_disj (Cl e) hC w1 (List.finRange b) (List.nodup_finRange b)
  funext y
  by_cases hy : y ∈ Finset.univ.image e
  · obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hy
    have hyC : e (i, j) ∈ Cl e j := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    rw [C1 j (List.mem_finRange j) _ hyC]
    unfold avg; rw [if_pos hy]
    rw [Cl, Finset.sum_image (fun x _ y _ h => hinjC j h), Finset.card_image_of_injective _ (hinjC j),
      Finset.sum_image (fun x _ y _ h => he h), Finset.card_image_of_injective _ he]
    have : ∀ i' : Fin a, w1 (e (i', j)) = (∑ j' : Fin b, w (e (i', j'))) / b := by
      intro i'
      have hm : e (i', j) ∈ Rw e i' := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
      rw [R1 i' (List.mem_finRange i') _ hm, Rw, Finset.sum_image (fun x _ y _ h => hinjR i' h),
        Finset.card_image_of_injective _ (hinjR i')]
      simp
    simp only [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type]
    rw [← Finset.sum_div, div_div]
    push_cast; ring_nf
  · have hy' : ∀ i j, e (i, j) ≠ y := by
      intro i j h; exact hy (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, h⟩)
    unfold avg; rw [if_neg hy]
    rw [C2 y, R2 y]
    · intro i _ h
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h; exact hy' i j hj
    · intro j _ h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact hy' i j hi

lemma smooth_sched (n : ℕ) : ∀ m, 0 < m → (∀ p, p.Prime → p ∣ m → p ≤ n) →
    ∀ {M : ℕ} (e : Fin m → Fin M), Function.Injective e →
      ∃ ss : List (Finset (Fin M)), legal n ss ∧ ∀ w, avgs ss w = avg (Finset.univ.image e) w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro hm0 hsm M e he
  by_cases h1 : m = 1
  · subst h1
    refine ⟨[], fun s hs => by simp at hs, fun w => ?_⟩
    funext y
    unfold avg avgs
    have : Finset.univ.image e = {e 0} := by
      ext z; simp
    rw [this]
    split_ifs with hy
    · rw [Finset.mem_singleton] at hy; subst hy; simp
    · rfl
  · have hp := Nat.minFac_prime h1
    set p := m.minFac
    have hpd : p ∣ m := Nat.minFac_dvd m
    set m' := m / p
    have hm : p * m' = m := Nat.mul_div_cancel' hpd
    have hm'0 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h | h
      · rw [h] at hm; omega
      · exact h
    have hm'lt : m' < m := Nat.div_lt_self hm0 hp.one_lt
    have hsm' : ∀ q, q.Prime → q ∣ m' → q ≤ n := fun q hq hqd =>
      hsm q hq (hqd.trans (Nat.div_dvd_of_dvd hpd))
    let e2 : Fin p × Fin m' → Fin M := fun x => e (Fin.cast hm (finProdFinEquiv x))
    have he2 : Function.Injective e2 := by
      intro x y h
      have := he h
      simpa using this
    have hrow : ∀ i : Fin p, ∃ ss : List (Finset (Fin M)), legal n ss ∧
        ∀ w, avgs ss w = avg (Rw e2 i) w := by
      intro i
      have hinj : Function.Injective (fun j => e2 (i, j)) := by
        intro j j' h; exact (Prod.ext_iff.1 (he2 h)).2
      exact IH m' hm'lt hm'0 hsm' _ hinj
    choose f hf1 hf2 using hrow
    refine ⟨(List.finRange m').map (Cl e2) ++ (List.finRange p).flatMap f, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hs
        rw [Cl, Finset.card_image_of_injective]
        · simp only [Finset.card_univ, Fintype.card_fin]
          exact hsm p hp hpd
        · intro i i' h; exact (Prod.ext_iff.1 (he2 h)).1
      · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hs
        exact hf1 i s hi
    · intro w
      rw [avgs_append, avgs_flatMap _ f (Rw e2) hf2, ← avgs_append, grid e2 he2]
      congr 1
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨x, rfl⟩
        refine ⟨finProdFinEquiv.symm (Fin.cast hm.symm x), ?_⟩
        simp only [e2, Equiv.apply_symm_apply]
        rfl

lemma advance_empty {M : ℕ} (q : Histogram M) : advance ∅ q = q := by
  have : permsOfFinset (∅ : Finset (Fin M)) = {1} := by
    ext h
    rw [memP, Finset.mem_singleton]
    constructor
    · intro H; refine Equiv.ext fun x => ?_; by_contra hc
      exact absurd (H x (by simpa using hc)) (Finset.notMem_empty _)
    · rintro rfl x hx; exact absurd rfl hx
  funext g; simp [advance, this]

lemma law_pad {M : ℕ} (j : ℕ) (ss : List (Finset (Fin M))) :
    law (List.replicate j ∅ ++ ss) = law ss := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ, List.cons_append, law, ih, advance_empty]

lemma legal_pad {M n : ℕ} (j : ℕ) (ss : List (Finset (Fin M))) (h : legal n ss) :
    legal n (List.replicate j ∅ ++ ss) := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · rw [List.eq_of_mem_replicate hs]; simp
  · exact h s hs

lemma reach_iff {M n : ℕ} (k : ℕ) (q : Histogram M) :
    q ∈ reachable M n k ↔ ∃ ss : List (Finset (Fin M)), ss.length = k ∧ legal n ss ∧ law ss = q := by
  induction k generalizing q with
  | zero =>
    simp only [reachable, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, fun s hs => by simp at hs, rfl⟩
    · rintro ⟨ss, rfl, -, rfl⟩; rfl
  | succ k ih =>
    simp only [reachable, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨q', hq', s, ⟨-, hs⟩, rfl⟩
      obtain ⟨ss, hl, hleg, rfl⟩ := (ih q').1 hq'
      refine ⟨s :: ss, by simp [hl], ?_, rfl⟩
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hs
      · exact hleg t ht
    · rintro ⟨ss, hl, hleg, rfl⟩
      match ss, hl with
      | s :: ss, hl =>
        refine ⟨law ss, (ih _).2 ⟨ss, by simpa using hl, fun t ht => hleg t (List.mem_cons_of_mem _ ht), rfl⟩,
          s, ⟨Finset.subset_univ _, hleg s List.mem_cons_self⟩, rfl⟩

lemma test_iff {M n r k : ℕ} : test M n r k = true ↔
    ∃ ss : List (Finset (Fin M)), ss.length ≤ k ∧ legal n ss ∧ balanced r (law ss) := by
  unfold test
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨q, hq, hb⟩
    obtain ⟨ss, hl, hleg, rfl⟩ := (reach_iff k q).1 hq
    exact ⟨ss, hl.le, hleg, hb⟩
  · rintro ⟨ss, hl, hleg, hb⟩
    refine ⟨law (List.replicate (k - ss.length) ∅ ++ ss), (reach_iff k _).2
      ⟨_, ?_, legal_pad _ _ hleg, rfl⟩, by rwa [law_pad]⟩
    simp; omega

lemma translate_one {M : ℕ} (q : Histogram M) : translate 1 q = q := by
  funext g; simp [translate]

lemma translate_mul {M : ℕ} (u v : Deck M) (q : Histogram M) :
    translate v (translate u q) = translate (v * u) q := by
  funext g; simp [translate, mul_assoc]

lemma adv_translate {M : ℕ} (s : Finset (Fin M)) (u : Deck M) (q : Histogram M) :
    advance s (translate u q) = translate u (advance (s.image (fun x => u⁻¹ x)) q) := by
  funext g
  simp only [advance, translate]
  apply Finset.sum_nbij' (fun h => u⁻¹ * h * u) (fun h => u * h * u⁻¹)
  · intro h hh
    simp only [memP] at hh ⊢
    intro x hx
    rw [Finset.mem_image]
    refine ⟨u x, hh _ ?_, by simp⟩
    intro e; apply hx; simp [Perm.mul_apply, e]
  · intro h hh
    simp only [memP, Finset.mem_image] at hh ⊢
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hh (u⁻¹ x) (by
      intro e; apply hx; rw [Perm.mul_apply, Perm.mul_apply, e]; simp)
    have : z = x := by simpa using hzx
    rw [← this]; exact hz
  · intro h _; simp [mul_assoc]
  · intro h _; simp [mul_assoc]
  · intro h _; congr 1; group

lemma run_law {M n : ℕ} : ∀ ops : List (Move M), ∃ (ss : List (Finset (Fin M))) (u : Deck M),
    ss.length = (charges ops).length ∧ (legal n (charges ops) → legal n ss) ∧
      run ops = translate u (law ss)
  | [] => ⟨[], 1, rfl, fun h => h, by simp [run, law, translate_one]⟩
  | .fixed v :: xs => by
    obtain ⟨ss, u, h1, h2, h3⟩ := run_law (n := n) xs
    exact ⟨ss, v * u, h1, h2, by rw [run, h3, translate_mul]⟩
  | .shuffle s :: xs => by
    obtain ⟨ss, u, h1, h2, h3⟩ := run_law (n := n) xs
    refine ⟨s.image (fun x => u⁻¹ x) :: ss, u, by simp [charges, h1], ?_, ?_⟩
    · intro hl t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · rw [Finset.card_image_of_injective _ (u⁻¹).injective]
        exact hl s (by simp [charges])
      · exact h2 (fun t' ht' => hl t' (by simp [charges, ht'])) t ht
    · rw [run, h3, adv_translate, law]

lemma run_shuffles {M : ℕ} (ss : List (Finset (Fin M))) :
    run (ss.map Move.shuffle) = law ss ∧ charges (ss.map Move.shuffle) = ss := by
  induction ss with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss ih => simp [run, law, charges, ih.1, ih.2]

lemma mass_translate {M : ℕ} (u : Deck M) (q : Histogram M) : mass (translate u q) = mass q := by
  unfold mass translate
  exact _root_.Equiv.sum_comp (Equiv.mulLeft u⁻¹) q

lemma balanced_of_translate {M r : ℕ} (u : Deck M) (q : Histogram M)
    (h : balanced r (translate u q)) : balanced r q := by
  intro a b ha hb
  have hb' : ∀ i j, u (b i) = u (b j) → i = j := fun i j e => hb i j (u.injective e)
  have := h a (fun i => u (b i)) ha hb'
  rw [mass_translate] at this
  rw [← this]
  congr 1
  unfold fiber translate
  symm
  rw [← _root_.Equiv.sum_comp (Equiv.mulLeft u)]
  apply Finset.sum_congr rfl
  intro f _
  simp [Perm.mul_apply]

lemma prime_le {M n p : ℕ} (hp : p.Prime) : ∀ ss : List (Finset (Fin M)), legal n ss →
    p ∣ mass (law ss) → p ≤ n
  | [], _, hd => by
    rw [law, mass_start] at hd; exact absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
  | s :: ss, hl, hd => by
    rw [law, mass_adv] at hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact ((hp.dvd_factorial).1 h).trans (hl s List.mem_cons_self)
    · exact prime_le hp ss (fun t ht => hl t (List.mem_cons_of_mem _ ht)) h

lemma stab_const {M : ℕ} (a : Fin M) (q : Histogram M) (v : ℕ)
    (hv : ∀ x : Fin M, (∑ f : Deck M, if f x = a then q f else 0) = v) (g : Deck M) :
    advance (Finset.univ.erase a) q g = v := by
  unfold advance
  have hP : permsOfFinset (Finset.univ.erase a) = Finset.univ.filter (fun h : Deck M => h a = a) := by
    ext h
    simp only [memP, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    constructor
    · intro H; by_contra hc; exact H a hc rfl
    · intro H x hx e; exact hx (e ▸ H)
  rw [hP, Finset.sum_filter, ← _root_.Equiv.sum_comp ((Equiv.inv (Deck M)).trans (Equiv.mulLeft g)),
    ← hv (g⁻¹ a)]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
  have e1 : (g * f⁻¹)⁻¹ * g = f := by group
  have e2 : (g * f⁻¹) a = a ↔ f (g⁻¹ a) = a := by
    rw [Perm.mul_apply]
    constructor
    · intro h
      have : f⁻¹ a = g⁻¹ a := Perm.eq_inv_iff_eq.2 h
      rw [← this]; simp
    · intro h
      have : f⁻¹ a = g⁻¹ a := Perm.inv_eq_iff_eq.2 h.symm
      rw [this]; simp
  rw [e1]
  by_cases h : f (g⁻¹ a) = a
  · rw [if_pos (e2.2 h), if_pos h]
  · rw [if_neg (fun h' => h (e2.1 h')), if_neg h]

lemma balanced_of_const {M : ℕ} (q : Histogram M) (v : ℕ) (hq : ∀ g, q g = v) :
    balanced M q := by
  intro a b ha hb
  have hab : Function.Bijective a := Finite.injective_iff_bijective.mp (fun i j h => ha i j h)
  have hbb : Function.Bijective b := Finite.injective_iff_bijective.mp (fun i j h => hb i j h)
  let ea := Equiv.ofBijective a hab
  let eb := Equiv.ofBijective b hbb
  let g0 : Deck M := ea.symm.trans eb
  have hg0 : ∀ i, g0 (a i) = b i := by
    intro i
    simp only [g0, Equiv.trans_apply]
    have : ea.symm (a i) = i := Equiv.ofBijective_symm_apply_apply a hab i
    rw [this]; rfl
  have hf : fiber q a b = v := by
    unfold fiber
    rw [Finset.sum_eq_single g0]
    · rw [if_pos hg0, hq]
    · intro g _ hg
      rw [if_neg]
      intro H
      apply hg
      refine Equiv.ext fun x => ?_
      have hx : a (ea.symm x) = x := Equiv.ofBijective_apply_symm_apply a hab x
      rw [← hx, H, hg0]
    · simp
  rw [hf, Nat.descFactorial_self]
  unfold mass
  simp [hq, Fintype.card_perm]

lemma uniform_of_balancedM {M : ℕ} (q : Histogram M) (h : balanced M q) (x y : Fin M) :
    M * D q x y = mass q := by
  have hq : ∀ g : Deck M, M.factorial * q g = mass q := by
    intro g
    have := h (fun i => i) (fun i => g i) (fun i j e => e) (fun i j e => g.injective e)
    rw [Nat.descFactorial_self] at this
    rw [← this]
    congr 1
    unfold fiber
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hg'
      rw [if_neg]; intro H; exact hg' (Equiv.ext H)
    · simp
  have hU : permsOfFinset (Finset.univ : Finset (Fin M)) = Finset.univ := by
    ext h; simp [memP]
  have hM : M ≠ 0 := by
    intro h0; subst h0; exact Fin.elim0 x
  have key : M.factorial * D q x y = (M - 1).factorial * mass q := by
    unfold D
    rw [Finset.mul_sum]
    have : ∀ g : Deck M, M.factorial * (if g x = y then q g else 0) =
        if g x = y then mass q else 0 := by
      intro g; split_ifs <;> simp [hq]
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hN := N_in (Finset.univ : Finset (Fin M)) x y (Finset.mem_univ _)
    rw [if_pos (Finset.mem_univ _), N, hU, Finset.card_univ, Fintype.card_fin] at hN
    rw [hN]
  rw [← Nat.mul_factorial_pred hM] at key
  have key2 : (M - 1).factorial * (M * D q x y) = (M - 1).factorial * mass q := by
    rw [← key]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) key2

lemma exists_not_mem4 (s : Finset (Fin 4)) (hs : s.card ≤ 3) : ∃ x, x ∉ s := by
  by_contra hc
  push Not at hc
  have : s = Finset.univ := Finset.eq_univ_iff_forall.2 hc
  rw [this] at hs; simp at hs

lemma lower4_3 (s3 s2 s1 : Finset (Fin 4)) (hl' : legal 3 [s3, s2, s1])
    (hb : balanced 4 (law [s3, s2, s1])) : False := by
  have hu : ∀ x y, avgs [s3, s2, s1] (fun z => if z = x then 1 else 0) y = (1 : ℚ) / 4 := by
    intro x y
    have h1 := D_law [s3, s2, s1] x y
    have h2 := uniform_of_balancedM _ hb x y
    have hm : (0 : ℚ) < mass (law [s3, s2, s1]) := by exact_mod_cast mass_law_pos _
    have h3 : (4 : ℚ) * D (law [s3, s2, s1]) x y = mass (law [s3, s2, s1]) := by exact_mod_cast h2
    rw [h1] at h3
    set A := avgs [s3, s2, s1] (fun z => if z = x then (1 : ℚ) else 0) y
    set m := (mass (law [s3, s2, s1]) : ℚ)
    have h4 : m * (4 * A - 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 hm.ne'
    · linear_combination h5 / 4
  obtain ⟨x, hx⟩ := exists_not_mem4 s1 (hl' s1 (by simp))
  obtain ⟨y, hy⟩ := exists_not_mem4 s3 (hl' s3 (by simp))
  have h := hu x y
  have hA : avg s1 (fun z => if z = x then (1 : ℚ) else 0) = fun z => if z = x then 1 else 0 := by
    funext z; unfold avg
    by_cases hz : z ∈ s1
    · rw [if_pos hz, Finset.sum_ite_eq', if_neg hx]
      have : z ≠ x := fun e => hx (e ▸ hz)
      simp [this]
    · rw [if_neg hz]
  simp only [avgs] at h
  rw [hA] at h
  unfold avg at h
  rw [if_neg hy] at h
  have hc2 := hl' s2 (by simp)
  by_cases h2 : y ∈ s2
  · rw [if_pos h2, Finset.sum_ite_eq'] at h
    by_cases hx2 : x ∈ s2
    · rw [if_pos hx2] at h
      have h' : (s2.card : ℚ) = 4 := by
        have := congrArg (fun t : ℚ => t⁻¹) h
        simpa using this
      have : s2.card = 4 := by exact_mod_cast h'
      omega
    · rw [if_neg hx2] at h; norm_num at h
  · rw [if_neg h2] at h
    by_cases hxy : y = x
    · simp [hxy] at h
    · simp [hxy] at h

lemma lower4 (ss : List (Finset (Fin 4))) (hl : ss.length ≤ 3) (hleg : legal 3 ss) :
    ¬ balanced 4 (law ss) := by
  intro hb
  have hlen : (List.replicate (3 - ss.length) ∅ ++ ss).length = 3 := by simp; omega
  rw [← law_pad (3 - ss.length)] at hb
  have hleg' := legal_pad (3 - ss.length) ss hleg
  obtain ⟨s3, s2, s1, hE⟩ := List.length_eq_three.1 hlen
  rw [hE] at hb hleg'
  exact lower4_3 s3 s2 s1 hleg' hb

lemma upper4_col (x : Fin 4) :
    avgs [({0, 3} : Finset (Fin 4)), {0, 1}, {2, 3}] (fun z => if z = x then (1 : ℚ) else 0) 3
      = 1 / 4 := by
  fin_cases x <;> simp [avgs, avg, Finset.sum_insert] <;> norm_num

lemma upper4 : balanced 4 (law [(Finset.univ.erase (3 : Fin 4)), {0, 3}, {0, 1}, {2, 3}]) := by
  have hm : mass (law [({0, 3} : Finset (Fin 4)), {0, 1}, {2, 3}]) = 8 := by
    simp only [law, mass_adv, mass_start]; rfl
  have hD : ∀ x : Fin 4, (∑ f : Deck 4, if f x = 3 then
      law [({0, 3} : Finset (Fin 4)), {0, 1}, {2, 3}] f else 0) = 2 := by
    intro x
    have h := D_law [({0, 3} : Finset (Fin 4)), {0, 1}, {2, 3}] x 3
    rw [upper4_col, hm] at h
    have : D (law [({0, 3} : Finset (Fin 4)), {0, 1}, {2, 3}]) x 3 = 2 := by
      have h' : (D (law [({0, 3} : Finset (Fin 4)), {0, 1}, {2, 3}]) x 3 : ℚ) = 2 := by
        rw [h]; norm_num
      exact_mod_cast h'
    exact this
  rw [law]
  exact balanced_of_const _ 2 (stab_const 3 _ 2 hD)

lemma bal0 {M : ℕ} (q : Histogram M) : balanced 0 q := by
  intro a b _ _
  simp [fiber, mass]

lemma att0 (M n : ℕ) : attainable M n 0 := ⟨[], fun s hs => by simp at hs, bal0 _⟩

lemma conj4 (M n r p : ℕ) (hrM : r ≤ M) (h : attainable M n r) (hp : p.Prime)
    (hd : p ∣ M.descFactorial r) : p ≤ n := by
  obtain ⟨ss, hleg, hb⟩ := h
  have hinj : ∀ i j : Fin r, Fin.castLE hrM i = Fin.castLE hrM j → i = j :=
    fun i j e => Fin.castLE_injective hrM e
  have := hb _ _ hinj hinj
  exact prime_le hp ss hleg (this ▸ dvd_mul_of_dvd_left hd _)

lemma conj3 (M n r : ℕ) (h : attainable M n r) : ∃ t,
      (∀ k, t ≤ k → costAtMost M n r k = some t) ∧
      IsLeast {l | ∃ ss : List (Finset (Fin M)),
        ss.length = l ∧ legal n ss ∧ balanced r (law ss)} t := by
  classical
  have hex : ∃ l, ∃ ss : List (Finset (Fin M)), ss.length = l ∧ legal n ss ∧ balanced r (law ss) := by
    obtain ⟨ss, hleg, hb⟩ := h
    exact ⟨_, ss, rfl, hleg, hb⟩
  refine ⟨Nat.find hex, ?_, ⟨Nat.find_spec hex, fun l hl => Nat.find_min' hex hl⟩⟩
  have key : ∀ k, test M n r k = true ↔ Nat.find hex ≤ k := by
    intro k
    rw [test_iff]
    constructor
    · rintro ⟨ss, hl, hleg, hb⟩
      exact (Nat.find_min' hex ⟨ss, rfl, hleg, hb⟩).trans hl
    · intro hk
      obtain ⟨ss, hl, hleg, hb⟩ := Nat.find_spec hex
      exact ⟨ss, hl ▸ hk, hleg, hb⟩
  intro k hk
  have hne : ((Finset.range (k+1)).filter fun t => test M n r t).Nonempty :=
    ⟨Nat.find hex, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), (key _).2 le_rfl⟩⟩
  simp only [costAtMost]
  rw [dif_pos hne]
  congr 1
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), (key _).2 le_rfl⟩)
  · exact Finset.le_min' _ _ _ (fun y hy => (key y).1 (Finset.mem_filter.1 hy).2)

lemma conj2 (M n : ℕ) : ∃ K, ∀ k ≥ K,
      IsGreatest {r | r ≤ M ∧ attainable M n r} (bestRank M n k) := by
  classical
  let f : ℕ → ℕ := fun r => if h : attainable M n r then (Classical.choose h).length else 0
  refine ⟨∑ r ∈ Finset.range (M+1), f r, fun k hk => ?_⟩
  have key : ∀ r, r ≤ M → (test M n r k = true ↔ attainable M n r) := by
    intro r hr
    rw [test_iff]
    constructor
    · rintro ⟨ss, _, hleg, hb⟩; exact ⟨ss, hleg, hb⟩
    · intro h
      refine ⟨Classical.choose h, ?_, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
      have h1 : f r ≤ ∑ r ∈ Finset.range (M+1), f r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      have h2 : f r = (Classical.choose h).length := by simp [f, h]
      omega
  set T := (Finset.range (M+1)).filter fun r => test M n r k with hT
  have hne : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨by simp, (key 0 (Nat.zero_le _)).2 (att0 M n)⟩⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup T hne id
  have hb : bestRank M n k = i := by rw [bestRank, ← hT, he]; rfl
  rw [hb]
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  have hiM : i ≤ M := by have := Finset.mem_range.1 hi1; omega
  refine ⟨⟨hiM, (key i hiM).1 hi2⟩, ?_⟩
  rintro r ⟨hrM, hr⟩
  have : r ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), (key r hrM).2 hr⟩
  have := Finset.le_sup (f := id) this
  rw [he] at this
  exact this

end OMA.S_mo_36071

theorem OMA.solution : type_of% @OMA.S_mo_36071.main := by
  open OMA.S_mo_36071 in
  refine ⟨?_, conj2, conj3, conj4, ?_, ?_, ?_, ?_, ?_⟩
  · intro M n r k
    rw [test_iff]
    constructor
    · rintro ⟨ss, hl, hleg, hb⟩
      obtain ⟨h1, h2⟩ := run_shuffles ss
      exact ⟨ss.map Move.shuffle, by rw [h2]; exact hl, by rw [h2]; exact hleg, by rw [h1]; exact hb⟩
    · rintro ⟨ops, hl, hleg, hb⟩
      obtain ⟨ss, u, h1, h2, h3⟩ := run_law (n := n) ops
      exact ⟨ss, h1 ▸ hl, h2 hleg, balanced_of_translate u _ (h3 ▸ hb)⟩
  · intro M n p hp hnp hpM
    refine ⟨⟨Nat.zero_le _, att0 M n⟩, ?_⟩
    rintro r ⟨hrM, hr⟩
    by_contra hc
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have := conj4 (M' + 1) n (r' + 1) p hrM hr hp (by
      rw [Nat.succ_descFactorial_succ]; exact dvd_mul_of_dvd_left hpM _)
    omega
  · intro M a q v hv
    exact balanced_of_const _ v (stab_const a q v hv)
  · intro M n hM
    constructor
    · intro h p hp hpM
      exact conj4 M n 1 p (by omega) h hp (by rw [Nat.descFactorial_one]; exact hpM)
    · intro h
      obtain ⟨ss, hleg, hav⟩ := smooth_sched n M hM h (fun x => x) (fun x y e => e)
      refine ⟨ss, hleg, bridge hM ss (fun w => ?_)⟩
      rw [hav]
      congr 1
      ext y; simp
  · intro a b n ha hb han hbn
    rw [test_iff]
    let e : Fin a × Fin b → Fin (a * b) := fun x => finProdFinEquiv x
    have he : Function.Injective e := finProdFinEquiv.injective
    refine ⟨(List.finRange b).map (Cl e) ++ (List.finRange a).map (Rw e), by simp; omega, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hs
        rw [Cl, Finset.card_image_of_injective]
        · simpa using han
        · intro i i' h; exact (Prod.ext_iff.1 (he h)).1
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
        rw [Rw, Finset.card_image_of_injective]
        · simpa using hbn
        · intro j j' h; exact (Prod.ext_iff.1 (he h)).2
    · refine bridge (Nat.mul_pos ha hb) _ (fun w => ?_)
      rw [grid e he]
      congr 1
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨finProdFinEquiv.symm y, finProdFinEquiv.apply_symm_apply y⟩
  · have hleg : legal 3 [(Finset.univ.erase (3 : Fin 4)), {0, 3}, {0, 1}, {2, 3}] := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨t, ht1, ht2⟩ := conj3 4 3 4 ⟨_, hleg, upper4⟩
    have hle : t ≤ 4 := ht2.2 ⟨_, rfl, hleg, upper4⟩
    have hge : 4 ≤ t := by
      obtain ⟨ss, hl, hleg', hb⟩ := ht2.1
      by_contra hc
      exact lower4 ss (by omega) hleg' hb
    have : t = 4 := by omega
    subst this
    exact ht1 4 le_rfl
