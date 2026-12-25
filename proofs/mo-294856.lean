import OMAStatements.S_mo_294856
import Mathlib

open OMA.S_mo_294856

theorem OMA.solution : type_of% @OMA.S_mo_294856.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H1O Pic H2Z H2O _ _ _ _ exp c1 iota hex1 hex2
    have hc1e : ∀ x : H1O, c1 (exp x) = 0 := fun x =>
      (AddMonoidHom.mem_ker.mp (hex1 ▸ ⟨x, rfl⟩))
    have hic1 : ∀ y : Pic, iota (c1 y) = 0 := fun y =>
      (AddMonoidHom.mem_ker.mp (hex2 ▸ ⟨y, rfl⟩))
    have hq1 : Nonempty ((Pic ⧸ c1.ker) ≃+ iota.ker) :=
      ⟨(QuotientAddGroup.quotientKerEquivRange c1).trans (AddEquiv.addSubgroupCongr hex2)⟩
    have hq2 : Nonempty ((Pic ⧸ exp.range) ≃+ c1.range) :=
      ⟨(QuotientAddGroup.quotientAddEquivOfEq hex1).trans (QuotientAddGroup.quotientKerEquivRange c1)⟩
    have hinj : Subsingleton H1O → Function.Injective c1 := fun hsub => by
      rw [← AddMonoidHom.ker_eq_bot_iff, ← hex1, eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x 0, map_zero]
      exact AddSubgroup.zero_mem _
    have hsurj : Subsingleton H2O → Function.Surjective c1 := fun hsub z => by
      have hz : z ∈ iota.ker := Subsingleton.elim (iota z) 0
      rw [← hex2] at hz
      exact hz
    have heq : Subsingleton H1O → Subsingleton H2O → Nonempty (Pic ≃+ H2Z) := fun h1 h2 =>
      ⟨AddEquiv.ofBijective c1 ⟨hinj h1, hsurj h2⟩⟩
    exact ⟨hc1e, hic1, hq1, hq2, hinj, hsurj, heq⟩
  · intro A B C D _ _ _ _ f δ g hex1 hex2
    constructor
    · constructor
      · intro h0 b
        have : b ∈ δ.ker := by change δ b = 0; rw [h0]; rfl
        rwa [← hex1] at this
      · intro hs
        ext b
        have : b ∈ δ.ker := hex1 ▸ hs b
        exact this
    · constructor
      · intro h0
        rw [← AddMonoidHom.ker_eq_bot_iff, ← hex2, eq_bot_iff]
        rintro _ ⟨b, rfl⟩
        rw [h0, AddMonoidHom.zero_apply, AddSubgroup.mem_bot]
      · intro hi
        rw [← AddMonoidHom.ker_eq_bot_iff] at hi
        ext b
        have : δ b ∈ g.ker := hex2 ▸ ⟨b, rfl⟩
        rwa [hi, AddSubgroup.mem_bot] at this
  · intro b2 h20 h11 h02 hsum hconj
    exact ⟨⟨fun h => h.2, fun h => ⟨hconj.trans h, h⟩⟩, fun h => by linarith⟩
  · exact ⟨0, 1, 0, 1, 0, rfl, rfl, rfl, by decide, by decide⟩
  · intro n hn
    exact ⟨n - 1, n + 1, by omega, by omega, by omega, by omega, by omega⟩
