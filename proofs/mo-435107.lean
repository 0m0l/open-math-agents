import OMAStatements.S_mo_435107

namespace OMA.Ray435107

open OMA.S_mo_435107

universe u v

/-- The ray: vertices and edges indexed by the naturals, edge `n` joins `n` and `n + 1`. -/
def Ray : TopGraph.{u,v} where
  Vertex := ULift.{u} ℕ
  Edge := ULift.{v} ℕ
  source e := ⟨e.down⟩
  target e := ⟨e.down + 1⟩

/-- The path graph on the naturals. -/
def P : SimpleGraph ℕ := SimpleGraph.fromRel (fun i j => j = i + 1)

lemma P_adj {i j : ℕ} : P.Adj i j ↔ (j = i + 1 ∨ i = j + 1) := by
  simp only [P, SimpleGraph.fromRel_adj]
  omega

lemma walk_le (k : ℕ) : ∀ {a c : ℕ} (p : (P.deleteEdges {s(k, k + 1)}).Walk a c),
    a ≤ k → c ≤ k := by
  intro a c p
  induction p with
  | nil => exact id
  | @cons a b c hadj p ih =>
    intro ha
    apply ih
    rw [SimpleGraph.deleteEdges_adj, P_adj] at hadj
    by_contra hb
    apply hadj.2
    have h1 : a = k := by omega
    have h2 : b = k + 1 := by omega
    subst h1 h2
    exact Set.mem_singleton _

lemma P_acyclic : P.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  rw [P_adj] at hvw
  rcases hvw with h | h
  · subst h
    have := walk_le v p le_rfl
    omega
  · subst h
    have e : s(w + 1, w) = s(w, w + 1) := Sym2.eq_swap
    rw [e] at p
    have := walk_le w p.reverse le_rfl
    omega

def code : (Ray.{u,v}).Vertex ⊕ (Ray.{u,v}).Edge → ℕ
  | .inl a => 2 * a.down
  | .inr e => 2 * e.down + 1

lemma code_injective : Function.Injective (code.{u,v}) := by
  intro x y h
  rcases x with a | e <;> rcases y with b | f <;> simp only [code] at h
  · have : a.down = b.down := by omega
    exact congrArg Sum.inl (ULift.ext _ _ this)
  · omega
  · omega
  · have : e.down = f.down := by omega
    exact congrArg Sum.inr (ULift.ext _ _ this)

lemma inc_adj_inl_inr (a : (Ray.{u,v}).Vertex) (e : (Ray.{u,v}).Edge) :
    (Ray.{u,v}).incidenceGraph.Adj (.inl a) (.inr e) ↔ (a.down = e.down ∨ a.down = e.down + 1) := by
  simp only [TopGraph.incidenceGraph, SimpleGraph.fromRel_adj, TopGraph.incidenceAdj, Ray,
    ne_eq, reduceCtorEq, not_false_eq_true, true_and, or_self]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg ULift.down h)
    · exact Or.inr (congrArg ULift.down h)
  · rintro (h | h)
    · exact Or.inl (ULift.ext _ _ h)
    · exact Or.inr (ULift.ext _ _ h)

lemma inc_adj_cases (x y : (Ray.{u,v}).Vertex ⊕ (Ray.{u,v}).Edge)
    (h : (Ray.{u,v}).incidenceGraph.Adj x y) :
    (∃ a e, x = .inl a ∧ y = .inr e ∧ (a.down = e.down ∨ a.down = e.down + 1)) ∨
    (∃ a e, y = .inl a ∧ x = .inr e ∧ (a.down = e.down ∨ a.down = e.down + 1)) := by
  rcases x with a | e <;> rcases y with b | f
  · simp [TopGraph.incidenceGraph, SimpleGraph.fromRel_adj, TopGraph.incidenceAdj] at h
  · exact Or.inl ⟨a, f, rfl, rfl, (inc_adj_inl_inr a f).1 h⟩
  · exact Or.inr ⟨b, e, rfl, rfl, (inc_adj_inl_inr b e).1 h.symm⟩
  · simp [TopGraph.incidenceGraph, SimpleGraph.fromRel_adj, TopGraph.incidenceAdj] at h

def codeHom : (Ray.{u,v}).incidenceGraph →g P where
  toFun := code
  map_rel' := by
    intro x y h
    rcases inc_adj_cases x y h with ⟨a, e, rfl, rfl, hae⟩ | ⟨a, e, rfl, rfl, hae⟩
    · rw [P_adj]; simp only [code]; omega
    · rw [P_adj]; simp only [code]; omega

lemma reach_inl (n : ℕ) :
    (Ray.{u,v}).incidenceGraph.Reachable (.inl ⟨0⟩) (.inl ⟨n⟩) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    refine ih.trans ?_
    have h1 : (Ray.{u,v}).incidenceGraph.Adj (.inl ⟨n⟩) (.inr ⟨n⟩) :=
      (inc_adj_inl_inr _ _).2 (Or.inl rfl)
    have h2 : (Ray.{u,v}).incidenceGraph.Adj (.inr ⟨n⟩) (.inl ⟨n + 1⟩) :=
      ((inc_adj_inl_inr _ _).2 (Or.inr rfl)).symm
    exact h1.reachable.trans h2.reachable

lemma Ray_isTree : (Ray.{u,v}).IsTree := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    simp [Ray]
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨.inl ⟨0⟩, ?_⟩
    intro w
    rcases w with a | e
    · exact reach_inl a.down
    · refine (reach_inl e.down).trans ?_
      exact ((inc_adj_inl_inr (⟨e.down⟩ : (Ray.{u,v}).Vertex) e).2 (Or.inl rfl)).reachable
  · exact SimpleGraph.IsAcyclic.comap codeHom code_injective P_acyclic

/-- The height function on the disjoint union. -/
noncomputable def fval : (Ray.{u,v}).Vertex ⊕ ((Ray.{u,v}).Edge × TopGraph.Interval) → ℝ
  | .inl a => (a.down : ℝ)
  | .inr p => (p.1.down : ℝ) + (p.2 : ℝ)

lemma fval_step (x y : (Ray.{u,v}).Vertex ⊕ ((Ray.{u,v}).Edge × TopGraph.Interval))
    (h : (Ray.{u,v}).GlueStep x y) : fval x = fval y := by
  rcases h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · simp [fval, Ray, TopGraph.zeroI]
  · simp [fval, Ray, TopGraph.oneI]

lemma fval_resp (x y : (Ray.{u,v}).Vertex ⊕ ((Ray.{u,v}).Edge × TopGraph.Interval))
    (h : Relation.EqvGen (Ray.{u,v}).GlueStep x y) : fval x = fval y := by
  induction h with
  | rel x y h => exact fval_step x y h
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

noncomputable def F : (Ray.{u,v}).Realization → ℝ :=
  Quotient.lift fval fval_resp

lemma cont_sum {V E : Type*} [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E]
    [DiscreteTopology E] (a : V → ℝ) (b : E → ℝ) :
    Continuous (fun x : V ⊕ (E × TopGraph.Interval) =>
      Sum.elim a (fun p => b p.1 + (p.2 : ℝ)) x) := by
  rw [continuous_sum_dom]
  constructor
  · exact continuous_of_discreteTopology
  · exact ((continuous_of_discreteTopology (f := b)).comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)

lemma F_cont : Continuous (F.{u,v}) := by
  refine continuous_coinduced_dom.mpr ?_
  have h := @cont_sum (Ray.{u,v}).Vertex (Ray.{u,v}).Edge ⊥ (discreteTopology_bot _) ⊥
    (discreteTopology_bot _) (fun a => (a.down : ℝ)) (fun e => (e.down : ℝ))
  convert h using 1
  funext x
  rcases x with a | p <;> rfl

lemma F_inl (n : ℕ) : F.{u,v} (Quotient.mk _ (.inl ⟨n⟩)) = (n : ℝ) := rfl

end OMA.Ray435107

open OMA.Ray435107 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435107.main) := by
  intro h
  obtain ⟨e, -, r, hr, -⟩ := h.2 Ray (Or.inl (Infinite.of_injective ULift.up ULift.up_injective))
    Ray_isTree
  have : CompactSpace OMA.S_mo_435107.ClosedDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : IsCompact (Set.range (fun x : OMA.S_mo_435107.ClosedDisk => F (r x))) :=
    isCompact_range (F_cont.comp r.continuous)
  obtain ⟨M, hM⟩ := hc.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hre : r (e (Quotient.mk _ (.inl ⟨n⟩))) = Quotient.mk _ (.inl ⟨n⟩) :=
    DFunLike.congr_fun hr _
  have hmem := hM ⟨e (Quotient.mk _ (.inl ⟨n⟩)), rfl⟩
  simp only at hmem
  rw [hre, F_inl] at hmem
  linarith
