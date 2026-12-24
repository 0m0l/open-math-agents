import OMAStatements.S_mo_257953

open OMA.S_mo_257953
open scoped BigOperators

private theorem degreeSum (G : NodalGraph) :
    (∑ v, deg G v) = 2 * G.edges.length := by
  unfold deg
  induction G.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_add_distrib] at *
    rw [ih]
    simp <;> omega

private def graph (G : NodalGraph) : SimpleGraph (Fin G.nV) :=
  SimpleGraph.fromRel (Adj G)

private theorem reaches (G : NodalGraph) {u v : Fin G.nV}
    (h : Relation.ReflTransGen (Adj G) u v) : (graph G).Reachable u v := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ hb ih =>
    by_cases hbc : b = c
    · simpa [hbc] using ih
    · exact ih.trans (SimpleGraph.Adj.reachable (by
        exact ⟨hbc, Or.inl hb⟩))

private theorem edgeBound (G : NodalGraph) (h : IsConnected G) :
    G.nV ≤ G.edges.length + 1 := by
  classical
  letI : Nonempty (Fin G.nV) := ⟨⟨0, h.1⟩⟩
  have hc : (graph G).Connected := ⟨fun u v => reaches G (h.2 u v)⟩
  have hb : Fintype.card (Fin G.nV) ≤ (graph G).edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using
      hc.card_vert_le_card_edgeSet_add_one
  have he : (graph G).edgeFinset ⊆ G.edges.toFinset.image (fun e => s(e.1, e.2)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro hm
      have ha : Adj G u v ∨ Adj G v u := by
        have ha : (graph G).Adj u v := (SimpleGraph.mem_edgeSet (G := graph G)).mp (SimpleGraph.mem_edgeFinset.mp hm)
        exact ha.2
      have hm' : (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges := by
        unfold Adj at ha
        tauto
      rcases hm' with hm' | hm'
      · exact Finset.mem_image.mpr ⟨(u, v), by simpa, rfl⟩
      · exact Finset.mem_image.mpr ⟨(v, u), by simpa, Sym2.eq_swap⟩
  have hcard := (Finset.card_le_card he).trans
    (Finset.card_image_le.trans (List.toFinset_card_le G.edges))
  simp at hb
  omega

private theorem omegaSum (G : NodalGraph) (h : IsConnected G) :
    (∑ v, omegaDeg G v) = 2 * (arithGenus G : ℤ) - 2 := by
  have hb := edgeBound G h
  have hg : G.nV ≤ totalGen G + G.edges.length + 1 := by omega
  simp only [arithGenus, Nat.cast_sub hg, Nat.cast_add, Nat.cast_one]
  simp only [omegaDeg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, degreeSum, totalGen]
  push_cast
  ring

private theorem isolated (G : NodalGraph) (v : Fin G.nV) (hc : IsConnected G)
    (hd : deg G v = 0) : G.nV = 1 := by
  have noAdj (u : Fin G.nV) : ¬ Adj G v u := by
    intro ha
    have hp (e : Fin G.nV × Fin G.nV) (he : e ∈ G.edges)
        (hv : e.1 = v ∨ e.2 = v) : 0 < deg G v := by
      unfold deg
      have hm := List.mem_map_of_mem (f := fun e : Fin G.nV × Fin G.nV =>
        (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) he
      have hh := List.le_sum_of_mem hm
      rcases hv with hv | hv <;> rw [if_pos hv] at hh <;> omega
    rcases ha with ha | ha
    · exact (Nat.ne_of_gt (hp _ ha (Or.inl rfl))) hd
    · exact (Nat.ne_of_gt (hp _ ha (Or.inr rfl))) hd
  have same (u : Fin G.nV) : v = u := by
    have hw := hc.2 v u
    induction hw with
    | refl => rfl
    | tail _ ha ih => exact (noAdj _ (ih.symm ▸ ha)).elim
  letI : Subsingleton (Fin G.nV) := ⟨fun a b => (same a).symm.trans (same b)⟩
  have hh : G.nV ≤ 1 := by
    simpa using Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Fin G.nV))
  have := hc.1
  omega

private theorem genusSingle (G : NodalGraph) (v : Fin G.nV) (hn : G.nV = 1) :
    arithGenus G = G.gen v + G.edges.length := by
  haveI : Unique (Fin G.nV) := ⟨⟨v⟩, fun a => Fin.ext (by omega)⟩
  have hv : (default : Fin G.nV) = v := Subsingleton.elim _ _
  simp [arithGenus, totalGen, Finset.univ_unique, Finset.sum_singleton, hn, hv]

private theorem stableVertex (G : NodalGraph) (v : Fin G.nV)
    (hc : IsConnected G) (hg : 2 ≤ arithGenus G) :
    0 < omegaDeg G v ↔ ¬ IsUnstable G v := by
  by_cases hd : deg G v = 0
  · have hn := isolated G v hc hd
    have he : G.edges.length = 0 := by
      haveI : Unique (Fin G.nV) := ⟨⟨v⟩, fun a => Fin.ext (by omega)⟩
      have hs := degreeSum G
      have hv : (default : Fin G.nV) = v := Subsingleton.elim _ _
      simp only [Finset.univ_unique, Finset.sum_singleton, hv, hd] at hs
      omega
    rw [genusSingle G v hn, he] at hg
    simp only [IsUnstable, omegaDeg, hd]
    omega
  · simp only [IsUnstable, omegaDeg]
    omega

private theorem contraction (G : NodalGraph) (hc : IsConnected G)
    (hg : 2 ≤ arithGenus G) (hs : ¬ IsStable G) : ∃ G', CanContract G G' := by
  have hu : ∃ v, IsUnstable G v := by
    by_contra hh
    exact hs ⟨hc, fun v => (stableVertex G v hc hg).2 (fun hv => hh ⟨v, hv⟩)⟩
  obtain ⟨v, hv⟩ := hu
  have hn : 1 < G.nV := by
    by_contra! hh
    have hn : G.nV = 1 := by have := hc.1; omega
    haveI : Unique (Fin G.nV) := ⟨⟨v⟩, fun a => Fin.ext (by omega)⟩
    have hs := degreeSum G
    have hvd : (default : Fin G.nV) = v := Subsingleton.elim _ _
    simp only [Finset.univ_unique, Finset.sum_singleton, hvd] at hs
    have := hv.2
    rw [genusSingle G v hn, hv.1] at hg
    omega
  have hd : deg G v = 1 ∨ deg G v = 2 := by
    have hne : deg G v ≠ 0 := fun hz => by have := isolated G v hc hz; omega
    have := hv.2
    omega
  let n := G.nV - 1
  have hn0 : 0 < n := by dsimp [n]; omega
  let z : Fin n := ⟨0, hn0⟩
  let es := (List.finRange n).drop 1 |>.map (fun i => (z, i))
  let extra := G.edges.length - 1 - es.length
  let G' : NodalGraph :=
    ⟨n, fun i => if i = z then totalGen G else 0, es ++ List.replicate extra (z,z)⟩
  have hlen : es.length = n - 1 := by simp [es]
  have he := edgeBound G hc
  have hev : G'.edges.length + 1 = G.edges.length := by
    change (es ++ List.replicate extra (z, z)).length + 1 = _
    simp [extra]
    dsimp [n] at *
    omega
  have hnv : G'.nV + 1 = G.nV := by change n + 1 = _; dsimp [n]; omega
  have hgen : totalGen G' = totalGen G := by
    change (∑ i : Fin n, if i = z then totalGen G else 0) = _
    simp
  have hr (i : Fin n) : Relation.ReflTransGen (Adj G') z i := by
    by_cases hi : i = z
    · subst i; exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      left
      change (z,i) ∈ es ++ _
      apply List.mem_append_left
      apply List.mem_map_of_mem
      rw [List.mem_drop_iff_getElem]
      refine ⟨i.val - 1, ?_, ?_⟩
      · simp
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        omega
      · apply Fin.ext
        simp
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        omega
  have rev {a b : Fin n} (h : Relation.ReflTransGen (Adj G') a b) :
      Relation.ReflTransGen (Adj G') b a := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih => exact ih.head he.symm
  have hconn : IsConnected G' := ⟨hn0, fun a b => (rev (hr a)).trans (hr b)⟩
  exact ⟨G', hc, hconn, hnv, hev, hgen, by unfold arithGenus; omega, v, hv, hd⟩

private theorem stabilization (G : NodalGraph) (hc : IsConnected G)
    (hg : 2 ≤ arithGenus G) :
    ∃ G', CanStabilize G G' ∧ IsStable G' ∧ arithGenus G' = arithGenus G ∧ G'.nV ≤ G.nV := by
  by_cases hs : IsStable G
  · exact ⟨G, Relation.ReflTransGen.refl, hs, rfl, le_rfl⟩
  · obtain ⟨H, hh⟩ := contraction G hc hg hs
    obtain ⟨K, hK, hKs, hKg, hKn⟩ := stabilization H hh.2.1 (hh.2.2.2.2.2.1 ▸ hg)
    exact ⟨K, (Relation.ReflTransGen.single hh).trans hK, hKs,
      hKg.trans hh.2.2.2.2.2.1, by have := hh.2.2.1; omega⟩
termination_by G.nV
decreasing_by have := hh.2.2.1; omega

private theorem bounds (G : NodalGraph) (hs : IsStable G) (hg : 2 ≤ arithGenus G) :
    G.nV ≤ 2 * arithGenus G - 2 ∧ G.edges.length ≤ 3 * arithGenus G - 3 := by
  have hh := omegaSum G hs.1
  have hV : (G.nV : ℤ) ≤ ∑ v, omegaDeg G v := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin G.nV)))
      (fun v _ => (show (1 : ℤ) ≤ omegaDeg G v by have := hs.2 v; omega))
  have hb := edgeBound G hs.1
  unfold arithGenus at *
  omega

open Polynomial LaurentPolynomial

private theorem coeffNat {k : Type} [Field k] (p : Polynomial k) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact (Finsupp.mapDomain_apply Nat.castEmbedding.injective _ _).trans (toFinsupp_apply p n)

private theorem coeffNeg {k : Type} [Field k] (p : Polynomial k) (n : ℤ) (hn : n < 0) :
    p.toLaurent.coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  change (m : ℤ) = n at hm
  omega

private theorem evalInvert {k : Type} [Field k] (q : Polynomial k) :
    Polynomial.eval₂RingHom LaurentPolynomial.C (T (-1)) q = invert q.toLaurent := by
  change _ = (invert.toRingHom.comp Polynomial.toLaurent) q
  congr 1
  apply Polynomial.ringHom_ext <;> simp

private theorem coeffShift {k : Type} [Field k] (p q : Polynomial k) (d n : ℤ)
    (h : p.toLaurent = T d * invert q.toLaurent) :
    p.toLaurent.coeff n = q.toLaurent.coeff (d - n) := by
  rw [h]
  have he : n = d + (n - d) := by omega
  conv_lhs => rw [he]
  rw [T, AddMonoidAlgebra.coeff_single_mul_add, one_mul, invert_apply]
  congr 1
  omega

private theorem sections (k : Type) [Field k] :
    H0Line k 0 = {s | ∃ c : k, s = (Polynomial.C c, Polynomial.C c)} ∧
      ∀ r : ℕ, 1 ≤ r → H0Line k (-(r : ℤ)) = {(0, 0)} := by
  constructor
  · ext ⟨p,q⟩
    change Polynomial.toLaurent p = _ ↔ ∃ c, (p,q) = _
    rw [evalInvert]
    constructor
    · intro h
      have hz := coeffShift p q 0 0 h
      have h0 : p.coeff 0 = q.coeff 0 := by
        exact (coeffNat p 0).symm.trans (hz.trans (coeffNat q 0))
      refine ⟨p.coeff 0, Prod.ext (Polynomial.ext fun n => ?_) (Polynomial.ext fun n => ?_)⟩
      · cases n with
        | zero => simp
        | succ n =>
          rw [Polynomial.coeff_C, if_neg (Nat.succ_ne_zero _), ← coeffNat]
          exact (coeffShift p q 0 _ h).trans (coeffNeg q _ (by omega))
      · cases n with
        | zero => simpa using h0.symm
        | succ n =>
          rw [Polynomial.coeff_C, if_neg (Nat.succ_ne_zero _), ← coeffNat]
          have he := coeffShift p q 0 (-(n.succ : ℤ)) h
          rw [show 0 - -(n.succ : ℤ) = (n.succ : ℤ) by omega, coeffNeg p _ (by omega)] at he
          exact he.symm
    · rintro ⟨c, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp
  · intro r hr
    ext ⟨p,q⟩
    change Polynomial.toLaurent p = _ ↔ (p,q) = (0,0)
    rw [evalInvert]
    constructor
    · intro h
      refine Prod.ext (Polynomial.ext fun n => ?_) (Polynomial.ext fun n => ?_)
      · rw [Polynomial.coeff_zero, ← coeffNat]
        exact (coeffShift p q _ _ h).trans (coeffNeg q _ (by omega))
      · rw [Polynomial.coeff_zero, ← coeffNat]
        have he := coeffShift p q (-(r : ℤ)) (-(r : ℤ) - (n : ℤ)) h
        rw [show -(r : ℤ) - (-(r : ℤ) - (n : ℤ)) = (n : ℤ) by omega,
          coeffNeg p _ (by omega)] at he
        exact he.symm
    · intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp

theorem OMA.solution : type_of% @OMA.S_mo_257953.main :=
  ⟨degreeSum, fun G h => ⟨edgeBound G h, omegaSum G h⟩, stableVertex,
    contraction, stabilization, bounds, sections⟩
