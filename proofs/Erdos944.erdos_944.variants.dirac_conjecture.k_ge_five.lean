import FormalConjectures.ErdosProblems.«944»

open Erdos944

private def oSh (i : ℕ) (j : Fin 4) : ℤ := if i % 2 = 0 then ![0, 1, 4, 5] j else ![-2, -1, 2, 3] j
private def eSh (i : ℕ) (j : Fin 8) : ℤ := if i % 2 = 0 then ![-4, -2, 1, 3, 4, 6, 9, 11] j else ![-3, -1, 0, 2, 5, 7, 8, 10] j
private def adjN (N : ℕ) (x : ℤ) : ℤ := if x < 0 then x + N else if (N : ℤ) ≤ x then x - N else x

set_option maxHeartbeats 0 in
private lemma o_inj (s : ℕ) (i i' : Fin s) (j j' : Fin 4)
    (h : 4 * (i.val : ℤ) + oSh i.val j = 4 * (i'.val : ℤ) + oSh i'.val j') : i = i' ∧ j = j' := by
  have := i.isLt; have := i'.isLt
  fin_cases j <;> fin_cases j' <;> unfold oSh at h <;> split at h <;> split at h <;>
    norm_num at h <;> constructor <;> apply Fin.ext <;> norm_num <;> omega

private def res (p : Fin 2 × Fin 8) : ℤ := (8 * (p.1.val : ℤ) + eSh p.1.val p.2) % 16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma res_inj : ∀ p q : Fin 2 × Fin 8, res p = res q → p = q := by decide +kernel

private lemma e_inj (s : ℕ) (hs : s % 2 = 1) (i i' : Fin s) (j j' : Fin 8)
    (h : adjN (8 * s + 1) (8 * (i.val : ℤ) + eSh i.val j) = adjN (8 * s + 1) (8 * (i'.val : ℤ) + eSh i'.val j')) :
    i = i' ∧ j = j' := by
  have hi := i.isLt; have hi' := i'.isLt
  have esb (n : ℕ) (k : Fin 8) : -4 ≤ eSh n k ∧ eSh n k ≤ 11 := by unfold eSh; split <;> fin_cases k <;> norm_num
  have h12 := esb i.val j; have h34 := esb i'.val j'
  have hne9 : ∀ u v : Fin 8, eSh 0 u - eSh 0 v ≠ 9 := by decide +kernel
  have nw (a b : Fin s) (u v : Fin 8) (hw : 8 * (a.val : ℤ) + eSh a.val u = 8 * (b.val : ℤ) + eSh b.val v + (8 * (s : ℤ) + 1)) : False := by
    have := esb a.val u; have := esb b.val v; have := a.isLt; have := b.isLt
    have ha0 : a.val + 1 = s := by omega
    have ha : a.val % 2 = 0 := by omega
    have hb : b.val = 0 := by omega
    have hs0 : eSh a.val u = eSh 0 u := by simp [eSh, ha]
    rw [hs0, hb] at hw
    exact hne9 u v (by omega)
  have hor : 8 * (i.val : ℤ) + eSh i.val j = 8 * (i'.val : ℤ) + eSh i'.val j' ∨
      8 * (i.val : ℤ) + eSh i.val j = 8 * (i'.val : ℤ) + eSh i'.val j' + (8 * s + 1) ∨
      8 * (i'.val : ℤ) + eSh i'.val j' = 8 * (i.val : ℤ) + eSh i.val j + (8 * s + 1) := by
    unfold adjN at h; (repeat' split at h) <;> omega
  rcases hor with hEq | hD | hD
  · let p : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩; let q : Fin 2 := ⟨i'.val % 2, Nat.mod_lt _ (by omega)⟩
    have hp : eSh i.val j = eSh p.val j := by simp [eSh, p]
    have hq : eSh i'.val j' = eSh q.val j' := by simp [eSh, q]
    obtain ⟨hpq', hj⟩ := Prod.mk.inj (res_inj (p, j) (q, j') (by simp only [res, p, q]; rw [← hp, ← hq]; omega))
    subst j'; have : eSh i.val j = eSh i'.val j := by rw [hp, hq, hpq']
    exact ⟨Fin.ext (by omega), rfl⟩
  · exact (nw i i' j j' (by exact_mod_cast hD)).elim
  · exact (nw i' i j' j (by exact_mod_cast hD)).elim

private def oD : List ℕ := [1, 3, 4, 5]
private def eD : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 15]
private def offs (D : List ℕ) : List ℤ := D.flatMap fun d => [-(d : ℤ), d]
private def near (D : List ℕ) (N : ℕ) (a b : ℤ) : Bool := (offs D).any fun d => (a - b - d) % (N : ℤ) == 0

private def clqB (adj : ℤ → ℤ → Bool) : ℕ → List ℤ → ℕ
  | 0, _ => 0
  | _, [] => 0
  | fuel + 1, a :: l => max (clqB adj fuel l) (1 + clqB adj fuel (l.filter (adj a)))

private lemma card_le_clqB (adj : ℤ → ℤ → Bool) (fuel : ℕ) (l : List ℤ) (hf : l.length ≤ fuel)
    (S : Finset ℤ) (hS : ∀ x ∈ S, x ∈ l) (hC : (S : Set ℤ).Pairwise fun x y => adj x y = true) :
    S.card ≤ clqB adj fuel l := by
  induction fuel generalizing l S with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst l
    simp [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => List.not_mem_nil (hS x hx))]
  | succ fuel ih =>
    cases l with
    | nil => simp [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => List.not_mem_nil (hS x hx))]
    | cons a l =>
      rw [clqB]; have hf' : l.length ≤ fuel := by simpa using hf
      by_cases ha : a ∈ S
      · have ht : (S.erase a).card ≤ clqB adj fuel (l.filter (adj a)) := ih _ ((List.length_filter_le _ _).trans hf') _
          (fun x hx => by have hx' := Finset.mem_erase.mp hx; exact List.mem_filter.mpr ⟨(List.mem_cons.mp (hS x hx'.2)).resolve_left hx'.1, hC ha hx'.2 hx'.1.symm⟩)
          (hC.mono fun _ hx => Finset.mem_of_mem_erase hx)
        have := Finset.card_erase_add_one ha; exact le_max_of_le_right (by omega)
      · exact le_max_of_le_left (ih l hf' S (fun x hx => (List.mem_cons.mp (hS x hx)).resolve_left fun h => ha (h ▸ hx)) hC)

private def cert (D : List ℕ) (N lim : ℕ) : Bool :=
  let O := offs D
  O.all fun a => O.all fun b => a == b || decide (clqB (near D N) O.length (O.filter fun x => near D N a x && near D N b x) ≤ lim)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma o_cert : cert oD 17 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma e_cert : cert eD 41 5 = true := by decide +kernel

private def gr (D : List ℕ) (N : ℕ) : SimpleGraph (ZMod N) where
  Adj a b := a ≠ b ∧ ∃ d ∈ offs D, (d : ZMod N) = a - b
  symm := ⟨fun _ _ ⟨hne, d, hd, he⟩ => ⟨hne.symm, -d, by
    simp only [offs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    obtain ⟨i, hi, h | h⟩ := hd <;> [exact ⟨i, hi, Or.inr (by simp [h])⟩; exact ⟨i, hi, Or.inl (by simp [h])⟩],
    by rw [Int.cast_neg, he, neg_sub]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma robust (D : List ℕ) (N M R lim : ℕ) (hD : ∀ a ∈ offs D, a.natAbs ≤ R) (hN : N = M ∨ 3 * R < N)
    (hc : cert D M lim = true) (e : Sym2 (ZMod N)) (S : Finset (ZMod N))
    (hC : (S : Set (ZMod N)).Pairwise fun x y => (gr D N).Adj x y ∨ s(x, y) = e) : S.card ≤ lim + 3 := by
  classical
  by_contra! hlg
  have ht : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∀ x y : ZMod N, x ∈ S → y ∈ S → x ≠ y → s(x, y) ≠ s(u, v) → (gr D N).Adj x y := by
    by_cases h : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬(gr D N).Adj u v
    · obtain ⟨u, hu, v, hv, huv, hn⟩ := h; have he := (hC hu hv huv).resolve_left hn
      exact ⟨u, hu, v, hv, huv, fun x y hx hy hxy hne => (hC hx hy hxy).resolve_right fun h => hne (h.trans he.symm)⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      push Not at h; exact ⟨u, hu, v, hv, huv, fun x y hx hy hxy _ => h x hx y hy hxy⟩
  obtain ⟨u, hu, v, hv, huv, hgood⟩ := ht
  let T := (S.erase u).erase v
  have hT : T.card + 2 = S.card := by
    have := Finset.card_erase_add_one hu; have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huv.symm, hv⟩); dsimp [T]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let P := T.erase w; have hp := Finset.card_erase_add_one hw
  have memT (x : ZMod N) (hx : x ∈ T) : x ∈ S ∧ x ≠ u ∧ x ≠ v := by
    obtain ⟨hxv, h⟩ := Finset.mem_erase.mp hx; obtain ⟨hxu, hxs⟩ := Finset.mem_erase.mp h; exact ⟨hxs, hxu, hxv⟩
  have hadj (x y : ZMod N) (hx : x ∈ T) (hy : y ∈ S) (hne : x ≠ y) : (gr D N).Adj x y := by
    obtain ⟨hxs, hxu, hxv⟩ := memT x hx
    refine hgood x y hxs hy hne fun h => ?_
    rcases (Sym2.mk_eq_mk_iff (p := (x, y)) (q := (u, v))).mp h with h | h
    · exact hxu (congrArg Prod.fst h)
    · exact hxv (congrArg Prod.fst h)
  obtain ⟨_, a, ha, hca⟩ := (hadj w u hw hu (memT w hw).2.1).symm
  obtain ⟨_, b, hb, hcb⟩ := (hadj w v hw hv (memT w hw).2.2).symm
  have hab : a ≠ b := fun h => huv (sub_left_inj.mp (hca.symm.trans (h ▸ hcb)))
  have hP (x : ZMod N) (hx : x ∈ P) : (gr D N).Adj x w ∧ (gr D N).Adj u x ∧ (gr D N).Adj v x := by
    obtain ⟨hxw, hxT⟩ := Finset.mem_erase.mp hx; obtain ⟨_, hxu, hxv⟩ := memT x hxT
    exact ⟨hadj x w hxT (memT w hw).1 hxw, (hadj x u hxT hu hxu).symm, (hadj x v hxT hv hxv).symm⟩
  let f (x : ZMod N) : ℤ := if hx : x ∈ P then ((hP x hx).1.2).choose else 0
  have hf (x : ZMod N) (hx : x ∈ P) : f x ∈ offs D ∧ (f x : ZMod N) = x - w := by simpa [f, hx] using ((hP x hx).1.2).choose_spec
  have hfInj : Set.InjOn f ↑P := fun x hx y hy h => sub_left_inj.mp (by rw [← (hf x hx).2, ← (hf y hy).2, h])
  have htr {x y : ZMod N} {p q : ℤ} (hp' : p ∈ offs D) (hq' : q ∈ offs D) (hpc : (p : ZMod N) = x - w)
      (hqc : (q : ZMod N) = y - w) (hxy : (gr D N).Adj x y) : near D M p q = true := by
    obtain ⟨_, d, hd, he⟩ := hxy
    simp only [near, List.any_eq_true, beq_iff_eq]; refine ⟨d, hd, ?_⟩
    have hdiv : (N : ℤ) ∣ p - q - d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, Int.cast_sub, hpc, hqc, he]; abel)
    rcases hN with rfl | hN
    · exact Int.emod_eq_zero_of_dvd hdiv
    · have := hD p hp'; have := hD q hq'; have := hD d hd
      have := Int.natAbs_sub_le p q; have := Int.natAbs_sub_le (p - q) d
      rw [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simp only [Int.natAbs_natCast]; omega), Int.zero_emod]
  simp only [cert, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have hbd : (P.image f).card ≤ lim := (card_le_clqB (near D M) _ _ (List.length_filter_le _ _) (P.image f)
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨hfx, hfxc⟩ := hf x hx
      simpa [htr ha hfx hca hfxc (hP x hx).2.1, htr hb hfx hcb hfxc (hP x hx).2.2] using hfx)
    (fun z hz z' hz' hne => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
      exact htr (hf x hx).1 (hf y hy).1 (hf x hx).2 (hf y hy).2
        (hadj x y (Finset.mem_of_mem_erase hx) (memT y (Finset.mem_of_mem_erase hy)).1 (ne_of_apply_ne f hne)))).trans ((hc a ha b hb).resolve_left hab)
  rw [Finset.card_image_of_injOn hfInj] at hbd; dsimp [P] at hbd; omega

universe u

private lemma realize (D : List ℕ) (a s : ℕ) (pos : Fin s × Fin a → ℤ) (sh : ℕ → Fin a → ℤ)
    (hbd : ∀ p, 0 ≤ pos p ∧ pos p < (a * s : ℕ)) (hinj : Function.Injective pos)
    (hcast : ∀ i : Fin s, ∀ j : Fin a, (pos (i, j) : ZMod (a * s + 1)) = ((a : ℤ) * i.val + sh i.val j : ℤ))
    (hdiff : ∀ i j j', j ≠ j' → sh i j - sh i j' ∈ offs D)
    (hrob : ∀ (e : Sym2 (ZMod (a * s + 1))) (S : Finset (ZMod (a * s + 1))),
      (S : Set (ZMod (a * s + 1))).Pairwise (fun x y => (gr D (a * s + 1)).Adj x y ∨ s(x, y) = e) → S.card ≤ a) :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 (s + 1) 1 := by
  classical
  let I := {x : ZMod (a * s + 1) // x ≠ -1}
  have hval (p : Fin s × Fin a) : ((pos p : ZMod (a * s + 1)).val : ℤ) = pos p := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (hbd p).1]; exact (hbd p).2.trans (by omega)
  let f (p : Fin s × Fin a) : I := ⟨(pos p : ZMod (a * s + 1)), fun h => by
    have hv := hval p; rw [h, ZMod.val_neg_one (a * s)] at hv; exact (hbd p).2.ne hv.symm⟩
  have hf : Function.Injective f := fun p q h => hinj ((hval p).symm.trans ((congrArg (fun x : I => (x.val.val : ℤ)) h).trans (hval q)))
  have hcard : Fintype.card (Fin s × Fin a) = Fintype.card I := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    change s * a = Fintype.card {x : ZMod (a * s + 1) // ¬x = -1}
    rw [Fintype.card_subtype_compl (fun x : ZMod (a * s + 1) => x = -1), ZMod.card]; simp [Nat.mul_comm]
  let e : (Fin s × Fin a) ≃ I := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)
  have hcol : ∀ x y : I, x ≠ y → (e.symm x).1 = (e.symm y).1 → (gr D (a * s + 1)).Adj x.val y.val := fun x y hxy hc => by
    have hx : (pos (e.symm x) : ZMod (a * s + 1)) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    have hy : (pos (e.symm y) : ZMod (a * s + 1)) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    have hd : (e.symm x).2 ≠ (e.symm y).2 := fun h => hxy (e.symm.injective (Prod.ext hc h))
    refine ⟨fun h => hxy (Subtype.ext h), _, hdiff (e.symm x).1 _ _ hd, ?_⟩
    rw [← hx, ← hy]
    change _ = (pos ((e.symm x).1, (e.symm x).2) : ZMod (a * s + 1)) - (pos ((e.symm y).1, (e.symm y).2) : ZMod (a * s + 1))
    rw [hcast, hcast, ← hc, Int.cast_sub, Int.cast_add, Int.cast_add]; abel
  let V := ULift.{u} (ZMod (a * s + 1))
  let enc : V ≃ ZMod (a * s + 1) := Equiv.ulift
  let G := ((gr D (a * s + 1))ᶜ).comap enc
  have hV : Fintype.card V = a * s + 1 := by rw [Fintype.card_congr enc, ZMod.card]
  have hdel (v : V) : ∃ c : {x : V // x ≠ v} → Fin s, ∀ x y, G.Adj x.val y.val → c x ≠ c y := by
    let off := -enc v - 1
    have ht' : enc v + off = -1 := by dsimp [off]; abel
    let tr (x : {x : V // x ≠ v}) : I := ⟨enc x.val + off, fun h => x.property (enc.injective ((add_left_inj off).mp (h.trans ht'.symm)))⟩
    refine ⟨fun x => (e.symm (tr x)).1, fun x y hxy he => ?_⟩
    obtain ⟨hne, hn⟩ := (SimpleGraph.compl_adj _ _ _).mp hxy
    have htne : tr x ≠ tr y := fun h => hne ((add_left_inj off).mp (congrArg Subtype.val h))
    have htr' := hcol _ _ htne he
    have htr_adj : (gr D (a * s + 1)).Adj (enc x.val) (enc y.val) := by
      simpa only [gr, tr, not_congr (add_left_inj off), add_sub_add_right_eq_sub] using htr'
    exact hn htr_adj
  have hcap (ed : Sym2 V) (S : Finset V) (hS : (S : Set V).Pairwise fun x y => ¬G.Adj x y ∨ s(x, y) = ed) : S.card ≤ a := by
    simpa using hrob (ed.map enc) (S.map enc.toEmbedding) fun x hx y hy hne => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
      rcases hS hp hq (ne_of_apply_ne enc hne) with hn | he
      · exact Or.inl (by_contra fun hAdj => hn ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hAdj⟩))
      · exact Or.inr (congrArg (Sym2.map enc) he)
  have hn (ed : Sym2 V) : ¬(G.deleteEdges {ed}).Colorable s := by
    rintro ⟨c⟩
    have hsum : Fintype.card V ≤ s * a := calc
      Fintype.card V = ∑ i : Fin s, (Finset.univ.filter fun x : V => c x = i).card := Finset.card_eq_sum_card_fiberwise (by simp)
      _ ≤ ∑ _ : Fin s, a := Finset.sum_le_sum fun i _ => hcap ed _ fun x hx y hy _ => by
          by_cases hG : G.Adj x y
          · exact Or.inr (by_contra fun hne => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hG, hne⟩) ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
          · exact Or.inl hG
      _ = s * a := by simp
    rw [hV, Nat.mul_comm a s] at hsum; omega
  have hχ : G.chromaticNumber = (s : ℕ∞) + 1 := SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨by obtain ⟨c, hc⟩ := hdel ⟨0⟩
        refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x = ⟨0⟩ then Fin.last s else (c ⟨x, hx⟩).castSucc) fun {x y} hxy => ?_⟩
        by_cases hx : x = ⟨0⟩ <;> by_cases hy : y = ⟨0⟩
        · exact (hxy.ne (hx.trans hy.symm)).elim
        · simp only [dif_pos hx, dif_neg hy]; exact (Fin.castSucc_ne_last _).symm
        · simp [hx, hy]
        · simpa [hx, hy] using hc ⟨x, hx⟩ ⟨y, hy⟩ hxy,
     fun h => hn s(⟨0⟩, ⟨0⟩) (h.mono_left fun _ _ hAdj => (SimpleGraph.deleteEdges_adj.mp hAdj).1)⟩
  refine ⟨V, G, ⟨by simpa using hχ, fun v => ?_⟩, fun edges hcrit => ?_⟩
  · obtain ⟨c, hc⟩ := hdel v
    let H := (⊤ : G.Subgraph).deleteVerts ({v} : Set V)
    have hcolH : H.coe.Colorable s := ⟨SimpleGraph.Coloring.mk (fun x => c ⟨x.val, x.property.2⟩) fun hxy => hc _ _ (H.coe_adj_sub _ _ hxy)⟩
    change H.coe.chromaticNumber < (⊤ : G.Subgraph).coe.chromaticNumber
    refine lt_of_lt_of_le ?_ (SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Subgraph.topIso (G := G)).symm.toHom)
    rw [hχ]; exact hcolH.chromaticNumber_le.trans_lt (ENat.natCast_lt_add_one_iff.mpr le_rfl)
  · by_contra! hnc
    let _ : Nonempty (Sym2 V) := ⟨s(⟨0⟩, ⟨0⟩)⟩
    obtain ⟨ed, hed⟩ := (Set.ncard_le_one_iff_subset_singleton (s := edges)).mp hnc
    have hle : (G.deleteEdges edges).chromaticNumber ≤ (s : ℕ∞) := (ENat.lt_add_one_iff (ENat.natCast_ne_top s)).mp (hχ ▸ hcrit)
    exact hn ed ((SimpleGraph.chromaticNumber_le_iff_colorable.mp hle).mono_left (SimpleGraph.deleteEdges_anti hed))

private lemma adj_cast (N : ℕ) (x : ℤ) : (adjN N x : ZMod N) = (x : ZMod N) := by
  by_cases h : x < 0
  · simp [adjN, h, Int.cast_add]
  · by_cases h' : (N : ℤ) ≤ x <;> simp [adjN, h, h', Int.cast_sub]

theorem OMA.solution : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five := fun k hk => by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  by_cases hs : s % 2 = 0
  · exact realize oD 4 s (fun p => 4 * (p.1.val : ℤ) + oSh p.1.val p.2) oSh
      (fun ⟨i, j⟩ => by have := i.isLt; dsimp only; unfold oSh; split <;> fin_cases j <;> norm_num <;> omega)
      (fun p q h => Prod.ext (o_inj s p.1 q.1 p.2 q.2 h).1 (o_inj s p.1 q.1 p.2 q.2 h).2)
      (fun _ _ => rfl) (fun _ j j' _ => by unfold oSh; split <;> revert j j' <;> decide +kernel)
      (fun e S hC => robust oD (4 * s + 1) 17 5 1 (by simp [offs, oD]) (Or.inr (by omega)) o_cert e S hC)
  · exact realize eD 8 s (fun p => adjN (8 * s + 1) (8 * (p.1.val : ℤ) + eSh p.1.val p.2)) eSh
      (fun ⟨i, j⟩ => by have := i.isLt; dsimp only; unfold eSh; split <;> fin_cases j <;> norm_num [adjN] <;> split <;> (try split) <;> omega)
      (fun p q h => Prod.ext (e_inj s (by omega) p.1 q.1 p.2 q.2 h).1 (e_inj s (by omega) p.1 q.1 p.2 q.2 h).2)
      (fun i j => adj_cast _ _)
      (fun _ j j' _ => by unfold eSh; split <;> revert j j' <;> decide +kernel)
      (fun e S hC => robust eD (8 * s + 1) 41 15 5 (by simp [offs, eD]) (by omega) e_cert e S hC)
