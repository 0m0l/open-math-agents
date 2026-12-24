import FormalConjectures.ErdosProblems.«629»

open Finset SimpleGraph

private def ln : Fin 7 → Finset (Fin 7) := ![{0, 1, 2}, {0, 3, 6}, {0, 4, 5}, {1, 3, 5}, {1, 4, 6}, {2, 3, 4}, {2, 5, 6}]
private def sd (v : Fin 14) : Fin 2 := if v.val < 7 then 0 else 1
private def gr : SimpleGraph (Fin 14) := (⊤ : SimpleGraph (Fin 2)).comap sd

private lemma witness : ∃ G : SimpleGraph (Fin 14), G.Colorable 2 ∧ 3 < G.listChromaticNumber := by
  classical
  have sz : ∀ i : Fin 7, (ln i).card = 3 := by decide +kernel
  have mLn : ∀ S : Finset (Fin 7), ∃ i : Fin 7, ln i ⊆ S ∨ Disjoint (ln i) S := by decide +kernel
  let lst (v : Fin 14) : Finset ℕ := (ln ⟨v.val % 7, Nat.mod_lt _ (by decide)⟩).image Fin.val
  have fch : gr.IsKChoosable 14 := fun L h => by
    obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp fun s => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · exact (show s.card ≤ 14 by simpa using card_le_univ s).trans ((h v).symm.trans_le (card_le_card (subset_biUnion_of_mem L hv)))
    exact ⟨Coloring.mk f fun adj e => adj.ne (inj e), hf⟩
  refine ⟨gr, ⟨Coloring.mk sd fun h => h⟩, ?_⟩
  have act : gr.IsKChoosable gr.listChromaticNumber := Nat.sInf_mem (s := {k | gr.IsKChoosable k}) ⟨14, fch⟩
  by_contra! sm
  have pick (v : Fin 14) : ∃ t ⊆ lst v, t.card = gr.listChromaticNumber :=
    exists_subset_card_eq (by simpa [lst, card_image_of_injective _ Fin.val_injective, sz] using sm)
  choose L sub hL using pick
  obtain ⟨C, hC⟩ := act L hL
  let lV (i : Fin 7) : Fin 14 := ⟨i.val, by omega⟩
  let rV (i : Fin 7) : Fin 14 := ⟨i.val + 7, by omega⟩
  obtain ⟨i, hit | av⟩ := mLn (univ.filter fun z : Fin 7 => ∃ i : Fin 7, C (lV i) = z.val)
  · obtain ⟨z, hz, e⟩ := mem_image.mp (sub (rV i) (hC (rV i)))
    rw [show (⟨(rV i).val % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = i from Fin.ext (by dsimp [rV]; omega)] at hz
    obtain ⟨u, hu⟩ := (mem_filter.mp (hit hz)).2
    exact C.valid (show sd (lV u) ≠ sd (rV i) by simp [lV, rV, sd, u.isLt]) (hu.trans e)
  · obtain ⟨z, hz, e⟩ := mem_image.mp (sub (lV i) (hC (lV i)))
    rw [show (⟨(lV i).val % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = i from Fin.ext (by dsimp [lV]; omega)] at hz
    exact disjoint_left.mp av hz (mem_filter.mpr ⟨mem_univ _, i, e.symm⟩)

private lemma compAux {m : ℕ} (hm : m ≤ 13) (S : Finset ℕ) (L : Fin m → Finset ℕ)
    (sub : ∀ v, L v ⊆ S) (sz : ∀ v, (L v).card = 3) : ∃ f : ℕ → Fin 9, ∀ v, Set.InjOn f (L v) := by
  classical
  induction bd : S.card using Nat.strong_induction_on generalizing S L with
  | h k ih =>
    by_cases sm : k ≤ 9
    · let f (x : ℕ) : Fin 9 := if hx : x ∈ S then ⟨(Fintype.equivFin S ⟨x, hx⟩).val, by have := (Fintype.equivFin S ⟨x, hx⟩).isLt; simp only [Fintype.card_coe] at this; omega⟩ else 0
      refine ⟨f, fun v a ha b hb eq => ?_⟩
      have code := congrArg Fin.val eq
      simp only [f, sub v ha, sub v hb, dif_pos] at code
      exact congrArg Subtype.val ((Fintype.equivFin S).injective (Fin.ext code))
    · let used := univ.biUnion fun v => (L v).powersetCard 2
      have us : used.card ≤ 39 := calc
        used.card ≤ ∑ v : Fin m, ((L v).powersetCard 2).card := card_biUnion_le
        _ = m * 3 := by simp [card_powersetCard, sz]
        _ ≤ 39 := by omega
      have asz : 45 ≤ (S.powersetCard 2).card := by rw [card_powersetCard]; exact Nat.choose_le_choose 2 (show 10 ≤ S.card by omega)
      obtain ⟨P, hP, hfr⟩ := not_subset.mp fun h : S.powersetCard 2 ⊆ used => by have := card_le_card h; omega
      obtain ⟨Psub, Psz⟩ := mem_powersetCard.mp hP
      obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp Psz
      have ha : a ∈ S := Psub (by simp); have hb : b ∈ S := Psub (by simp)
      have sep (v : Fin m) (h1 : a ∈ L v) (h2 : b ∈ L v) : False :=
        hfr (mem_biUnion.mpr ⟨v, mem_univ _, mem_powersetCard.mpr ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, by simp [ne]⟩⟩)
      let g (x : ℕ) := if x = a then b else x
      have inj (v : Fin m) : Set.InjOn g (L v) := fun x hx y hy he => by
        change x ∈ L v at hx; change y ∈ L v at hy; by_cases xa : x = a <;> by_cases ya : y = a <;> simp_all [g]
      have sub' (v : Fin m) : (L v).image g ⊆ S.erase a := fun x hx => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hx; by_cases ea : t = a <;> simp [g, ea, ne.symm, hb, sub v ht]
      obtain ⟨f, hf⟩ := ih _ (bd ▸ card_erase_lt_of_mem ha) (S.erase a) (fun v => (L v).image g) sub' (fun v => (card_image_of_injOn (inj v)).trans (sz v)) rfl
      exact ⟨f ∘ g, fun v x hx y hy e => inj v hx hy (hf v (mem_image_of_mem g hx) (mem_image_of_mem g hy) e)⟩

private def occ (xs : List ℕ) (r : ℕ) := xs.countP (·.testBit r)
private def ch4 (n : ℕ) : ℕ := if n < 10 then (#[0, 0, 0, 0, 1, 5, 15, 35, 70, 126] : Array ℕ)[n]?.getD 0 else n.choose 4
private def chc (xs : List ℕ) (m : ℕ) : ℤ := (ch4 (xs.countP fun z => z &&& m == 0) : ℕ)
private def thr (t : ℕ → ℤ) (a b c d : ℕ) := t (a ||| d) + t (b ||| d) + t (c ||| d) - t (a ||| b ||| d) - t (a ||| c ||| d) - t (b ||| c ||| d) + t (a ||| b ||| c ||| d)
private def est (xs : List ℕ) : Prop :=
  let u := thr (chc xs); let t := u 1 2 4 0
  u 1 2 8 0 ≤ t → u 1 4 8 0 ≤ t → u 2 4 8 0 ≤ t → t + 3 * (chc xs 8 - u 1 2 4 8) ≤ 83
private instance (xs : List ℕ) : Decidable (est xs) := by unfold est; infer_instance
private def rm (s : ℕ) (xs : List ℕ) := (List.range 4).all fun r => decide (occ xs r ≤ 3 ∧ (s < 2 ^ r → occ xs r = 3))
private def fits (xs : List ℕ) := (List.range 4).all fun r => decide (occ xs r = 3)
private def ver : ℕ → ℕ → List ℕ → Bool
  | 0, n, xs => let all := List.replicate n 0 ++ xs; if fits all then decide (est all) else true
  | s + 1, n, xs => if rm (s + 1) xs then (List.range (n + 1)).all fun j => ver s (n - j) (List.replicate j (s + 1) ++ xs) else true
private def ini (a b c : ℕ) := List.replicate c 13 ++ (List.replicate b 14 ++ (List.replicate a 15 ++ []))
private def blk (a b c : ℕ) := ver 12 (9 - a - b - c) (ini a b c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma all_ck : (List.range 4).all (fun a => (List.range 4).all fun b => (List.range 4).all fun c =>
    decide (3 < a + b + c) || blk a b c) = true := by decide +kernel

private lemma checked : ver 15 9 [] = true := by
  have br (s n : ℕ) (xs : List ℕ) (h : ∀ j < n + 1, ver s (n - j) (List.replicate j (s + 1) ++ xs) = true) : ver (s + 1) n xs = true := by
    rw [ver]; split
    · simpa only [List.all_eq_true, List.mem_range] using h
    · rfl
  apply br; intro a _; apply br; intro b _; apply br; intro c _
  change blk a b c = true
  by_cases ex : 3 < a + b + c
  · have bad : ¬rm 12 (ini a b c) = true := fun al => by
      have h := (of_decide_eq_true (List.all_eq_true.mp al 3 (by decide))).1
      have v : occ (ini a b c) 3 = c + b + a := by
        simp [ini, occ, List.countP_replicate, show (13 : ℕ).testBit 3 = true by decide,
          show (14 : ℕ).testBit 3 = true by decide, show (15 : ℕ).testBit 3 = true by decide, add_assoc]
      omega
    unfold blk; rw [ver, if_neg bad]
  · have h := all_ck
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
    exact (h a (by omega) b (by omega) c (by omega)).resolve_left ex

private lemma ver_sound (s n : ℕ) (acc ys : List ℕ) (hy : ys.length = n) (bd : ∀ y ∈ ys, y ≤ s)
    (tot : ∀ r < 4, occ (ys ++ acc) r = 3) (ok : ver s n acc = true) : est (ys ++ acc) := by
  induction s generalizing n acc ys with
  | zero =>
    have e : ys = List.replicate n 0 := List.eq_replicate_iff.mpr ⟨hy, fun y h => by have := bd y h; omega⟩
    subst ys
    have fit : fits (List.replicate n 0 ++ acc) = true := by simpa [fits] using tot
    simpa only [ver, fit, if_true, decide_eq_true_eq] using ok
  | succ s ih =>
    have rm' : rm (s + 1) acc = true := by
      simp only [rm, List.all_eq_true, List.mem_range, decide_eq_true_eq]; intro r hr
      have e := tot r hr; simp only [occ, List.countP_append] at e ⊢
      refine ⟨by omega, fun low => ?_⟩
      have no : ys.countP (·.testBit r) = 0 := List.countP_eq_zero.mpr fun x hx => by simp [Nat.testBit_lt_two_pow (lt_of_le_of_lt (bd x hx) low)]
      omega
    let j := ys.count (s + 1); let zs := ys.filter fun x => !(x == s + 1)
    have perm : (zs ++ List.replicate j (s + 1)).Perm ys := by simpa [zs, j, List.filter_beq] using List.filter_append_perm (fun x : ℕ => !(x == s + 1)) ys
    have len := perm.length_eq; simp only [List.length_append, List.length_replicate, hy] at len
    have ok' := (List.all_eq_true.mp (by simpa only [ver, rm', if_true] using ok)) j (List.mem_range.mpr (by omega))
    have pp : (zs ++ (List.replicate j (s + 1) ++ acc)).Perm (ys ++ acc) := by rw [← List.append_assoc]; exact perm.append_right acc
    have ans := ih (n - j) (List.replicate j (s + 1) ++ acc) zs (by omega)
      (fun x hx => by obtain ⟨hx, ne⟩ := List.mem_filter.mp hx; have := bd x hx; simp at ne; omega)
      (fun r hr => (pp.countP_eq _).trans (tot r hr)) ok'
    have eq : chc (zs ++ (List.replicate j (s + 1) ++ acc)) = chc (ys ++ acc) := funext fun _ => by unfold chc; rw [pp.countP_eq]
    simpa only [est, eq] using ans

private abbrev P := Fin 9
private def miss (a : Finset P) := aᶜ.powersetCard 4
private def cov (a b c : Finset P) := miss a ∪ miss b ∪ miss c
private def pk (b : Fin 4 → Bool) : ℕ := (b 0).toNat + 2 * (b 1).toNat + 4 * (b 2).toNat + 8 * (b 3).toNat

private lemma pk_spec : ∀ b : Fin 4 → Bool, pk b ≤ 15 ∧ ∀ i : Fin 4, (pk b).testBit i.val = b i ∧ (pk b &&& 2 ^ i.val = 0 ↔ b i = false) := by decide +kernel

private lemma four_lists (a b c d : Finset P) (ha : a.card = 3) (hb : b.card = 3) (hc : c.card = 3) (hd : d.card = 3)
    (ab : (cov a b d).card ≤ (cov a b c).card) (ac : (cov a c d).card ≤ (cov a b c).card) (bc : (cov b c d).card ≤ (cov a b c).card) :
    (cov a b c).card + 3 * (miss d \ cov a b c).card ≤ 83 := by
  let rows : Fin 4 → Finset P := ![a, b, c, d]
  let f (z : P) := pk fun j => decide (z ∈ rows j)
  let box (m : ℕ) := (univ.filter fun i : P => f i &&& m = 0).powersetCard 4
  have cntT {n : ℕ} (g : Fin n → ℕ) (p : ℕ → Bool) : (List.ofFn g).countP p = (univ.filter fun i => p (g i)).card := by
    calc _ = ∑ i, if p (g i) then 1 else 0 := by
          induction n with | zero => simp | succ n ih => rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]; exact add_comm _ _
      _ = _ := by simp
  have ch4_eq (n : ℕ) : ch4 n = n.choose 4 := by
    by_cases h : n < 10
    · exact (by decide +kernel : ∀ i : Fin 10, ch4 i.val = i.val.choose 4) ⟨n, h⟩
    · simp [ch4, h]
  have bCard (m : ℕ) : ((box m).card : ℤ) = chc (List.ofFn f) m := by simp only [box, chc, card_powersetCard, cntT, beq_iff_eq, ch4_eq]
  have bInt (x y : ℕ) : box x ∩ box y = box (x ||| y) := by
    ext U; simp only [box, mem_inter, mem_powersetCard, subset_iff, mem_filter, mem_univ, true_and, Nat.and_or_distrib_left, Nat.or_eq_zero_iff]; aesop
  have c3 (x y z : Finset (Finset P)) : ((x ∪ y ∪ z).card : ℤ) = x.card + y.card + z.card - (x ∩ y).card - (x ∩ z).card - (y ∩ z).card + (x ∩ y ∩ z).card := by
    have h1 := card_union_add_card_inter x y; have h2 := card_union_add_card_inter (x ∪ y) z
    have h3 := card_union_add_card_inter (x ∩ z) (y ∩ z); rw [union_inter_distrib_right] at h2
    rw [show x ∩ z ∩ (y ∩ z) = x ∩ y ∩ z by ext; simp] at h3; omega
  let bnd (x y z w : ℕ) := box (x ||| w) ∪ box (y ||| w) ∪ box (z ||| w)
  have bndC (x y z w : ℕ) : ((bnd x y z w).card : ℤ) = thr (chc (List.ofFn f)) x y z w := by
    simp only [bnd, c3, bInt, bCard, thr]; simp only [Nat.or_left_comm, Nat.or_comm, Nat.or_self]
  have cGain : ((box 8 \ bnd 1 2 4 0).card : ℤ) = chc (List.ofFn f) 8 - thr (chc (List.ofFn f)) 1 2 4 8 := by
    have h := card_sdiff_add_card_inter (box 8) (bnd 1 2 4 0)
    rw [inter_comm, show bnd 1 2 4 0 ∩ box 8 = bnd 1 2 4 8 by simp only [bnd, union_inter_distrib_right, bInt]; rfl] at h
    rw [← bCard, ← bndC]; omega
  have hs (j : Fin 4) : (rows j).card = 3 := by fin_cases j <;> assumption
  have cnt (r : Fin 4) : occ (List.ofFn f) r.val = 3 := by
    rw [occ, cntT, ← hs r]; exact congrArg Finset.card (by ext z; simp only [mem_filter, mem_univ, true_and, f, ((pk_spec _).2 r).1, decide_eq_true_eq])
  have bVal (r : Fin 4) : box (2 ^ r.val) = miss (rows r) :=
    congrArg (Finset.powersetCard 4) (by ext z; simp only [mem_filter, mem_univ, true_and, f, ((pk_spec _).2 r).2, decide_eq_false_iff_not, mem_compl])
  have e := ver_sound 15 9 [] (List.ofFn f) (by simp)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (pk_spec _).1) (fun r hr => by simpa using cnt ⟨r, hr⟩) checked
  simp only [List.append_nil, est] at e; rw [← cGain] at e
  have v0 : box 1 = miss a := bVal 0; have v1 : box 2 = miss b := bVal 1; have v2 : box 4 = miss c := bVal 2; have v3 : box 8 = miss d := bVal 3
  simp only [← bndC, bnd, Nat.or_zero, v0, v1, v2, v3] at e
  exact_mod_cast e (by exact_mod_cast ab) (by exact_mod_cast ac) (by exact_mod_cast bc)

private lemma sm_side {m : ℕ} (hm : m ≤ 13) (A : Finset (Fin m)) (ord : A.card ≤ Aᶜ.card) (L : Fin m → Finset P) (hs : ∀ v, (L v).card = 3) :
    ∃ t : Finset P, ∀ v, ∃ z ∈ L v, (z ∈ t ↔ v ∈ A) := by
  classical
  let ctn (a : Finset P) := aᶜ.image fun x => insert x a
  let lft := A.biUnion fun v => miss (L v); let rgt := Aᶜ.biUnion fun v => ctn (L v)
  let T := (univ : Finset P).powersetCard 4
  have tc : T.card = 126 := by simp [T, card_powersetCard, Fintype.card_fin]; decide
  have tot : A.card + Aᶜ.card = m := by simp
  have rbd : rgt.card ≤ Aᶜ.card * 6 := calc
    _ ≤ ∑ v ∈ Aᶜ, (ctn (L v)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ Aᶜ, 6 := sum_le_sum fun v _ => by simpa only [card_compl, hs, Fintype.card_fin] using (card_image_le : (ctn (L v)).card ≤ (L v)ᶜ.card)
    _ = _ := by simp
  have lb : lft.card + rgt.card < 126 := by
    by_cases six : A.card = 6
    · let U (s : Finset (Fin m)) := s.biUnion fun i => miss (L i)
      obtain ⟨B, hB, best⟩ := exists_max_image (A.powersetCard 3) (fun s => (U s).card) (powersetCard_nonempty.mpr (by omega))
      obtain ⟨sub, thB⟩ := mem_powersetCard.mp hB; obtain ⟨i, j, k, ij, ik, jk, Bf⟩ := card_eq_three.mp thB
      have max3 (x y z : Fin m) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) : (cov (L x) (L y) (L z)).card ≤ (U B).card := by
        simpa [U, cov, union_assoc] using best {x, y, z} (mem_powersetCard.mpr ⟨fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption,
          by rw [card_insert_of_notMem (by simp [xy, xz]), card_insert_of_notMem (by simp [yz]), card_singleton]⟩)
      have eqB : U B = cov (L i) (L j) (L k) := by simp [Bf, U, cov, union_assoc]
      have hi : i ∈ A := sub (Bf ▸ by simp)
      have hj : j ∈ A := sub (Bf ▸ by simp)
      have hk : k ∈ A := sub (Bf ▸ by simp)
      let rem := A \ B; have rc : rem.card = 3 := by dsimp [rem]; rw [card_sdiff_of_subset sub, six, thB]
      let g (d : Fin m) := (miss (L d) \ U B).card
      obtain ⟨d, hd, gm⟩ := exists_max_image rem g (card_pos.mp (by omega))
      obtain ⟨da, db⟩ := mem_sdiff.mp hd; rw [Bf] at db
      have gain : (U B).card + 3 * g d ≤ 83 := by
        dsimp [g]; rw [eqB]
        exact four_lists _ _ _ _ (hs i) (hs j) (hs k) (hs d)
          (eqB ▸ max3 i j d ij (fun e => db (by simp [← e])) (fun e => db (by simp [← e])) hi hj da)
          (eqB ▸ max3 i k d ik (fun e => db (by simp [← e])) (fun e => db (by simp [← e])) hi hk da)
          (eqB ▸ max3 j k d jk (fun e => db (by simp [← e])) (fun e => db (by simp [← e])) hj hk da)
      have h83 : lft.card ≤ 83 := calc
        lft.card ≤ (U B ∪ rem.biUnion fun v => miss (L v) \ U B).card := card_le_card fun t ht => by
          obtain ⟨v, va, vt⟩ := mem_biUnion.mp ht
          by_cases tb : t ∈ U B
          · exact mem_union_left _ tb
          · exact mem_union_right _ (mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨va, fun vb => tb (mem_biUnion.mpr ⟨v, vb, vt⟩)⟩, mem_sdiff.mpr ⟨vt, tb⟩⟩)
        _ ≤ (U B).card + ∑ v ∈ rem, g v := (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
        _ ≤ (U B).card + ∑ _ ∈ rem, g d := Nat.add_le_add_left (sum_le_sum gm) _
        _ ≤ 83 := by simpa [rc] using gain
      omega
    · have p : lft.card ≤ A.card * 15 := card_biUnion_le.trans_eq (by simp [miss, card_powersetCard, card_compl, hs, Fintype.card_fin, show Nat.choose 6 4 = 15 by decide])
      omega
  have gap : ¬T ⊆ lft ∪ rgt := fun h => by have := (card_le_card h).trans (card_union_le lft rgt); omega
  obtain ⟨t, ht, out⟩ := not_subset.mp gap
  have ct := (mem_powersetCard.mp ht).2
  refine ⟨t, fun v => ?_⟩
  by_cases hv : v ∈ A
  · by_contra! h
    exact out (mem_union_left _ (mem_biUnion.mpr ⟨v, hv, mem_powersetCard.mpr ⟨fun z hz => mem_compl.mpr fun hl => by simpa [hv, hz] using h z hl, ct⟩⟩))
  · by_contra! h
    have incl : L v ⊆ t := fun z hz => by_contra fun zt => by simpa [hv, zt] using h z hz
    obtain ⟨x, e⟩ := card_eq_one.mp (show (t \ L v).card = 1 by rw [card_sdiff_of_subset incl, ct, hs v])
    have hx : x ∈ t \ L v := e ▸ mem_singleton_self x
    refine out (mem_union_right _ (mem_biUnion.mpr ⟨v, mem_compl.mpr hv, mem_image.mpr ⟨x, mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩⟩))
    ext y; refine ⟨fun h => (mem_insert.mp h).elim (· ▸ (mem_sdiff.mp hx).1) (incl ·), fun h => ?_⟩
    by_cases ya : y ∈ L v
    · exact mem_insert_of_mem ya
    · have := mem_sdiff.mpr ⟨h, ya⟩; rw [e, mem_singleton] at this; simp [this]

theorem OMA.solution : type_of% @Erdos629.erdos_629.variants.n_three := by
  classical
  refine le_antisymm (by obtain ⟨G, hcol, hchi⟩ := witness; exact Erdos629.n_le G hcol hchi) ?_
  by_contra! sm
  have hn13 : Erdos629.n 3 ≤ 13 := by omega
  obtain ⟨G, ⟨B⟩, lg⟩ := Nat.sInf_mem (s := {m | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ 3 < G.listChromaticNumber}) ⟨14, witness⟩
  refine Nat.not_lt_of_ge (Nat.sInf_le (s := {k | G.IsKChoosable k}) fun L hs => ?_) lg
  obtain ⟨f, inj⟩ := compAux hn13 (univ.biUnion L) L (fun i => subset_biUnion_of_mem L (mem_univ i)) hs
  let M (v : Fin (Erdos629.n 3)) := (L v).image f
  have msz (v) : (M v).card = 3 := (card_image_of_injOn (inj v)).trans (hs v)
  let A : Finset (Fin (Erdos629.n 3)) := univ.filter fun v => (B v).val = 0
  have hsp : ∃ t : Finset P, ∀ v, ∃ z ∈ M v, (z ∈ t ↔ v ∈ A) := by
    by_cases h : A.card ≤ Aᶜ.card
    · exact sm_side hn13 A h M msz
    · obtain ⟨t, ht⟩ := sm_side hn13 Aᶜ (by rw [compl_compl]; exact le_of_not_ge h) M msz
      exact ⟨tᶜ, fun v => by obtain ⟨z, hz, e⟩ := ht v; exact ⟨z, hz, by simpa [mem_compl] using e.not⟩⟩
  obtain ⟨t, good⟩ := hsp
  have pick (v : Fin (Erdos629.n 3)) : ∃ x ∈ L v, (f x ∈ t ↔ (B v).val = 0) := by
    obtain ⟨z, hz, sd⟩ := good v; obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; exact ⟨x, hx, sd.trans (by simp only [A, mem_filter, mem_univ, true_and])⟩
  choose C hL hsd using pick
  exact ⟨Coloring.mk C fun {u v} adj e => B.valid adj (Fin.ext (by have := (B u).isLt; have := (B v).isLt; have : (B u).val = 0 ↔ (B v).val = 0 := (hsd u).symm.trans (e ▸ hsd v); omega)), hL⟩
