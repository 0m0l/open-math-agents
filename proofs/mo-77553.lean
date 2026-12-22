import OMAStatements.S_mo_77553
open CategoryTheory OMA.S_mo_77553
-- Term-mode proof; the generic filter is the principal filter of a point x of p: dense sets must contain the singleton condition.
theorem OMA.solution : type_of% @OMA.S_mo_77553.main := fun _ =>
  ⟨fun _ => ⟨fun ⟨a, b, c⟩ => ⟨a, fun _ _ h => b ⟨⟨h⟩⟩, fun _ _ hp hq => (c hp hq).imp fun _ ⟨r, ⟨f⟩, ⟨g⟩⟩ => ⟨r, f.le, g.le⟩⟩,
    fun ⟨a, b, c⟩ => ⟨a, fun _ _ f => b f.le, fun _ _ hp hq => (c hp hq).imp fun _ ⟨r, f, g⟩ => ⟨r, ⟨⟨⟨f⟩⟩⟩, ⟨⟨⟨g⟩⟩⟩⟩⟩⟩,
  fun _ => ⟨fun h p => (h p).imp fun _ ⟨a, ⟨f⟩⟩ => ⟨a, f.le⟩, fun h p => (h p).imp fun _ ⟨a, b⟩ => ⟨a, ⟨⟨⟨b⟩⟩⟩⟩⟩,
  fun _ hD ⟨_, x, hx⟩ => ⟨(x ∈ ·.1), hx, ⟨⟨⟨{x}, x, rfl⟩, rfl⟩, fun _ _ f h => f.le h,
    fun _ _ hp hq => ⟨⟨{x}, x, rfl⟩, rfl, ⟨⟨⟨fun _ h => h ▸ hp⟩⟩⟩, ⟨⟨⟨fun _ h => h ▸ hq⟩⟩⟩⟩⟩,
    fun _ ⟨n, e⟩ => e ▸ let ⟨q, h, ⟨f⟩⟩ := hD n ⟨{x}, x, rfl⟩; let ⟨_, hy⟩ := q.2; ⟨q, f.le hy ▸ hy, h⟩⟩⟩
