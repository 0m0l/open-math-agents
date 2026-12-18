import OMAStatements.S_mo_134198

open OMA.S_mo_134198

namespace OMA.P_mo_134198

lemma offdiag (G : SimpleGraph) (v w : G.V) (hne : v ≠ w) :
    G.adj v w ↔ Intersects (incEdges G v) (incEdges G w) := by
  constructor
  · intro h
    exact ⟨(v,w), ⟨h, Or.inl rfl⟩, ⟨h, Or.inr rfl⟩⟩
  · rintro ⟨⟨a,b⟩, ⟨h, ha | hb⟩, ⟨_, hc | hd⟩⟩
    · exact False.elim (hne (ha.symm.trans hc))
    · change a = v at ha
      change b = w at hd
      simpa [ha, hd] using h
    · change b = v at hb
      change a = w at hc
      exact G.symm (by simpa [hb, hc] using h)
    · exact False.elim (hne (hb.symm.trans hd))

lemma diag (G : SimpleGraph) (v : G.V) :
    Intersects (incEdges G v) (incEdges G v) ↔ ∃ u : G.V, G.adj v u := by
  constructor
  · rintro ⟨⟨a,b⟩, ⟨h, ha | hb⟩, _⟩
    · change a = v at ha
      exact ⟨b, by simpa [ha] using h⟩
    · change b = v at hb
      exact ⟨a, G.symm (by simpa [hb] using h)⟩
  · rintro ⟨u,h⟩
    exact ⟨(v,u), ⟨h, Or.inl rfl⟩, ⟨h, Or.inl rfl⟩⟩

lemma undir (G : SimpleGraph) (v w : G.V) :
    G.adj v w ↔ relUndir (F_undir G v) (F_undir G w) := by
  constructor
  · intro h
    have hn : v ≠ w := fun he => G.irrefl w (he ▸ h)
    constructor
    · intro u hu hw
      exact hn (hu.symm.trans hw)
    · exact (offdiag G v w hn).mp h
  · intro h
    have hn : v ≠ w := fun he => h.1 v rfl he
    exact (offdiag G v w hn).mpr h.2

lemma in_char (D : Digraph) :
    (∀ v w : D.V, D.arc v w ↔ Subset (inNbr D v) (inNbr D w)) ↔
      (IsReflRel D.arc ∧ IsTransRel D.arc) := by
  constructor
  · intro h
    constructor
    · intro v
      exact (h v v).mpr (fun _ ha => ha)
    · intro x y z hxy hyz
      exact (h x z).mpr (fun a ha => (h y z).mp hyz a ((h x y).mp hxy a ha))
  · rintro ⟨hr,ht⟩ v w
    constructor
    · intro h a ha
      exact ht ha h
    · intro h
      exact h v (hr v)

lemma out_char (D : Digraph) :
    (∀ v w : D.V, D.arc v w ↔ Subset (outNbr D w) (outNbr D v)) ↔
      (IsReflRel D.arc ∧ IsTransRel D.arc) := by
  constructor
  · intro h
    constructor
    · intro v
      exact (h v v).mpr (fun _ ha => ha)
    · intro x y z hxy hyz
      exact (h x z).mpr (fun a ha => (h x y).mp hxy a ((h y z).mp hyz a ha))
  · rintro ⟨hr,ht⟩ v w
    constructor
    · intro h a ha
      exact ht h ha
    · intro h
      exact h w (hr w)

lemma arrows (D : Digraph) (v w : D.V) :
    D.arc v w ↔ Intersects (outArrows D v) (inArrows D w) := by
  constructor
  · intro h
    exact ⟨(v,w), ⟨h,rfl⟩, ⟨h,rfl⟩⟩
  · rintro ⟨⟨a,b⟩,⟨h,ha⟩,⟨_,hb⟩⟩
    change a = v at ha
    change b = w at hb
    simpa [ha,hb] using h

lemma dir (D : Digraph) (v w : D.V) :
    D.arc v w ↔ relDir (F_dir D v) (F_dir D w) :=
  arrows D v w

def positive : Digraph := ⟨Bool, fun v w => v = false ∨ w = true⟩
def negative : Digraph := ⟨Bool, fun v w => v = false ∧ w = true⟩
def pairGraph : SimpleGraph := ⟨Bool, Ne, fun _ h => h rfl, fun h => Ne.symm h⟩

end OMA.P_mo_134198

open OMA.P_mo_134198

theorem OMA.solution : type_of% @OMA.S_mo_134198.main := by
  refine ⟨offdiag, diag, undir, in_char, out_char, arrows, dir, ?_, ?_, ?_⟩
  · refine ⟨positive, ⟨false,true,Or.inl rfl, ?_⟩, (in_char positive).mpr ⟨?_,?_⟩⟩
    · simp [positive]
    · intro v
      cases v <;> simp [positive]
    · intro x y z hxy hyz
      change x = false ∨ y = true at hxy
      change y = false ∨ z = true at hyz
      change x = false ∨ z = true
      rcases hxy with h | h
      · exact Or.inl h
      · rcases hyz with h' | h'
        · simp [h] at h'
        · exact Or.inr h'
  · refine ⟨negative, ⟨false,true,rfl,rfl⟩, ?_, ?_, dir negative⟩
    · intro x y z hxy hyz
      exact ⟨hxy.1, hyz.2⟩
    · intro h
      have hr := ((in_char negative).mp h).1 false
      exact Bool.noConfusion hr.2
  · refine ⟨pairGraph, false, (diag pairGraph false).mpr ⟨true, ?_⟩, pairGraph.irrefl false, undir pairGraph⟩
    change false ≠ true
    decide
