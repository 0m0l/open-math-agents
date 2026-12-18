import OMAStatements.S_mo_72775

/-! Credit: @bigdegenenergy.

The cubic bipartite vertex-cover problem embeds by the identity on graph
encodings. The remaining hypotheses concern machine implementations: a
hardness reduction for that source problem and a verifier for the target.
-/

namespace OMA.R_mo_72775_R1

open S_mo_72775 (Bits IsComparability encodeGraph GraphCount Machine execute run
  InSharpP graphOracle ReducesToGraphCount)
open scoped Classical

/-- The unchanged encoding of a nonempty cubic bipartite graph gives its
vertex-cover count when submitted to the target oracle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    0 < n → G.IsBipartite → G.IsRegularOfDegree 3 →
    graphOracle (encodeGraph G) =
      some (Nat.bits (Nat.card {s : Set (Fin n) // G.IsVertexCover s}))

/-- Hardness for the partial vertex-cover oracle on nonempty cubic bipartite
inputs. A successful run cannot query outside that domain. -/
def H2 : Prop :=
  ∀ f : Bits → ℕ, InSharpP f →
    ∃ (M : Machine) (time : Polynomial ℕ), ∀ x : Bits,
      run M (fun y =>
        if h : ∃ k : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          0 < n ∧ G.IsBipartite ∧ G.IsRegularOfDegree 3 ∧ y = encodeGraph G ∧
          k = Nat.card {s : Set (Fin n) // G.IsVertexCover s}
        then some (Nat.bits h.choose) else none)
        (time.eval x.length) x [] = some (Nat.bits (f x))

/-- A polynomial-time verifier, without an oracle, recognizes legal encodings
and checks independent sets via characteristic bits followed by zero padding.
The witness length equals the input length, whether or not the input is legal. -/
def H3 : Prop :=
  ∃ (M : Machine) (time : Polynomial ℕ) (accept : Bits → Bits → Bool), ∀ x : Bits,
    (∀ w : Bits, w.length = x.length →
      run M (fun _ => none) (time.eval x.length) x w = some [accept x w]) ∧
    (∀ w : Fin x.length → Bool, accept x (List.ofFn w) = true ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (s : Set (Fin n)),
        x = encodeGraph G ∧ IsComparability G ∧ G.maxDegree = 3 ∧ G.IsIndepSet s ∧
        w = fun i => if hi : i.val < n then decide ((⟨i.val, hi⟩ : Fin n) ∈ s) else false)

theorem rectangular_rows {n d : ℕ} (a b : Fin n → List Bool)
    (ha : ∀ i, (a i).length = d) (hb : ∀ i, (b i).length = d)
    (h : (List.ofFn a).flatten = (List.ofFn b).flatten) : a = b := by
  have hm (c : Fin n → List Bool) (hc : ∀ i, (c i).length = d) :
      (List.ofFn c).map List.length = List.ofFn (fun _ : Fin n => d) := by
    rw [List.map_ofFn]
    congr 1
    exact funext hc
  funext i
  have hi : i.val < (List.ofFn a).length := by simpa using i.isLt
  have hi' : i.val < (List.ofFn b).length := by simpa using i.isLt
  have ea := List.drop_take_succ_flatten_eq_getElem (List.ofFn a) i.val hi
  have eb := List.drop_take_succ_flatten_eq_getElem (List.ofFn b) i.val hi'
  rw [hm a ha, h] at ea
  rw [hm b hb] at eb
  simpa using ea.symm.trans eb

private theorem vertex_prefix (n : ℕ) (tail : Bits) :
    (List.replicate n true ++ false :: tail).takeWhile id = List.replicate n true := by
  induction n with
  | zero => simp [List.takeWhile]
  | succ n ih => simp [List.replicate_succ, List.takeWhile, ih]

private theorem encode_size {n : ℕ} (G : SimpleGraph (Fin n)) :
    ((encodeGraph G).takeWhile id).length = n := by
  simp [encodeGraph, List.append_assoc, vertex_prefix]

private theorem encodeGraph_inj {n : ℕ} (G K : SimpleGraph (Fin n))
    (h : encodeGraph G = encodeGraph K) : G = K := by
  unfold encodeGraph at h
  have h' := (List.append_right_injective (List.replicate n true ++ [false])) h
  have hr := rectangular_rows _ _ (fun _ => List.length_ofFn) (fun _ => List.length_ofFn) h'
  ext i j
  have hij := congrFun (List.ofFn_injective (congrFun hr i)) j
  simpa using hij

private theorem graphCount_unique {x : Bits} {a b : ℕ}
    (ha : GraphCount x a) (hb : GraphCount x b) : a = b := by
  obtain ⟨n, G, rfl, _, _, rfl⟩ := ha
  obtain ⟨m, K, h, _, _, rfl⟩ := hb
  have hn : n = m := by rw [← encode_size G, h, encode_size]
  subst m
  rw [encodeGraph_inj G K h]

private theorem bipartite_comparability {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : G.IsBipartite) : IsComparability G := by
  obtain ⟨a, b, hab⟩ := h.exists_isBipartiteWith
  have hd := Set.disjoint_left.mp hab.disjoint
  refine ⟨fun i j => i ∈ a ∧ j ∈ b ∧ G.Adj i j, ?_, ?_⟩
  · exact {
      irrefl := fun _ h => hd h.1 h.2.1
      trans := fun _ _ _ hij hjk => (hd hjk.1 hij.2.1).elim }
  · intro i j
    constructor
    · intro hij
      rcases hab.mem_of_adj hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact Or.inl ⟨hi, hj, hij⟩
      · exact Or.inr ⟨hj, hi, hij.symm⟩
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
      · exact h
      · exact h.symm

/-- Complementation works without any assumption on the degree or bipartition. -/
private theorem indep_card_eq_cover_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nat.card {s : Set (Fin n) // G.IsIndepSet s} =
      Nat.card {s : Set (Fin n) // G.IsVertexCover s} := by
  apply Nat.card_congr
  exact {
    toFun := fun s => ⟨s.valᶜ, G.isVertexCover_compl.mpr s.property⟩
    invFun := fun s => ⟨s.valᶜ, G.isIndepSet_compl_iff_isVertexCover.mpr s.property⟩
    left_inv := fun s => Subtype.ext (compl_compl s.val)
    right_inv := fun s => Subtype.ext (compl_compl s.val) }

/-- The combinatorial special case; no complexity-theoretic hypotheses. -/
theorem cubic_bipartite_oracle : H1 := by
  intro n G hn hb hr
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : GraphCount (encodeGraph G)
      (Nat.card {s : Set (Fin n) // G.IsVertexCover s}) :=
    ⟨n, G, rfl, bipartite_comparability hb, hr.maxDegree_eq,
      (indep_card_eq_cover_card G).symm⟩
  have he : ∃ k, GraphCount (encodeGraph G) k := ⟨_, hc⟩
  rw [graphOracle, dif_pos he, graphCount_unique he.choose_spec hc]

private theorem execute_extend (M : Machine) {o p : Bits → Option Bits}
    (h : ∀ x a, o x = some a → p x = some a) (t : ℕ) (q : Fin M.states)
    (s : Fin 3 → Bits) (y : Bits) (hy : execute M o t q s = some y) :
    execute M p t q s = some y := by
  induction t generalizing q s with
  | zero => simp [execute] at hy
  | succ t ih =>
    cases hs : M.step q (fun i => (s i).head?) <;> simp only [execute, hs] at hy ⊢
    · exact hy
    · exact ih _ _ hy
    · exact ih _ _ hy
    · cases ho : o (s 2) with
      | none => simp [ho] at hy
      | some a =>
        rw [ho] at hy
        rw [h _ a ho]
        exact ih _ _ hy

private theorem witness_injective {n m : ℕ} (hle : n ≤ m) :
    Function.Injective (fun s : Set (Fin n) => fun i : Fin m =>
      if hi : i.val < n then decide ((⟨i.val, hi⟩ : Fin n) ∈ s) else false) := by
  intro s t h
  ext i
  have hi := congrFun h (Fin.castLE hle i)
  simpa [i.isLt] using hi

private theorem accept_count (accept : Bits → Bits → Bool) (x : Bits)
    (ha : ∀ w : Fin x.length → Bool, accept x (List.ofFn w) = true ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (s : Set (Fin n)),
        x = encodeGraph G ∧ IsComparability G ∧ G.maxDegree = 3 ∧ G.IsIndepSet s ∧
        w = fun i => if hi : i.val < n then decide ((⟨i.val, hi⟩ : Fin n) ∈ s) else false)
    {k : ℕ} (hk : GraphCount x k) :
    Nat.card {w : Fin x.length → Bool // accept x (List.ofFn w) = true} = k := by
  obtain ⟨n, G, hx, hc, hd, rfl⟩ := hk
  have hle : n ≤ x.length := by
    rw [hx, encodeGraph]
    simp
  let F : {s : Set (Fin n) // G.IsIndepSet s} →
      {w : Fin x.length → Bool // accept x (List.ofFn w) = true} :=
    fun s => ⟨_, (ha _).2 ⟨n, G, s, hx, hc, hd, s.property, rfl⟩⟩
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective F
  constructor
  · intro a b hab
    exact Subtype.ext (witness_injective hle (congrArg Subtype.val hab))
  · intro w
    obtain ⟨m, K, s, hy, _, _, hs, hw⟩ := (ha w.val).1 w.property
    have he := hx.symm.trans hy
    have hn : n = m := by rw [← encode_size G, he, encode_size]
    subst m
    cases encodeGraph_inj G K he
    exact ⟨⟨s, hs⟩, Subtype.ext hw.symm⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_72775.main := by
  intro h1 h2 h3
  constructor
  · obtain ⟨M, time, accept, hv⟩ := h3
    let f : Bits → ℕ := fun x =>
      Nat.card {w : Fin x.length → Bool // accept x (List.ofFn w) = true}
    refine ⟨f, ?_, ?_, ?_⟩
    · refine ⟨M, Polynomial.X, time, accept, fun x => ?_⟩
      rw [Polynomial.eval_X]
      exact ⟨(hv x).1, rfl⟩
    · intro x k hk
      exact accept_count accept x (hv x).2 hk
    · intro x hx
      haveI : IsEmpty {w : Fin x.length → Bool // accept x (List.ofFn w) = true} :=
        ⟨fun w => by
          obtain ⟨n, G, _, he, hc, hd, _, _⟩ := (hv x).2 w.val |>.mp w.property
          exact hx ⟨_, n, G, he, hc, hd, rfl⟩⟩
      exact Nat.card_of_isEmpty
  · intro f hf
    obtain ⟨M, time, hr⟩ := h2 f hf
    refine ⟨M, time, fun x => ?_⟩
    apply execute_extend M ?_ _ _ _ _ (hr x)
    intro y a ha
    split at ha
    · rename_i h
      obtain ⟨n, G, hn, hb, hc, rfl, hk⟩ := h.choose_spec
      rw [h1 n G hn hb hc, ← hk]
      exact ha
    · contradiction

end OMA.R_mo_72775_R1
