import OMAStatements.S_mo_234144
import Mathlib

-- Problem: mo-234144
-- Upstream: https://mathoverflow.net/questions/234144
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_234144.main := by
  intro T
  refine ⟨?_, ?_⟩
  · let L : OMA.S_mo_234144.SSet :=
      { obj := fun n => {x : ∀ r, (T.stage r).obj n // ∀ r, (T.down r).fn n (x (r + 1)) = x r}
        res := fun {m n} f x => ⟨fun r => (T.stage r).res f (x.1 r), fun r => by
          rw [(T.down r).nat, x.2 r]⟩
        rid := fun n x => Subtype.ext (funext fun r => (T.stage r).rid n (x.1 r))
        comp := fun g f x => Subtype.ext (funext fun r => (T.stage r).comp g f (x.1 r)) }
    refine ⟨L, fun r => ⟨fun n x => x.1 r, fun f x => rfl⟩, ?_, ?_, ?_⟩
    · intro n x r; exact x.2 r
    · intro n x hx; exact ⟨⟨x, hx⟩, fun r => rfl⟩
    · intro n x y h; exact Subtype.ext (funext h)
  · intro hK0 hF L π hL n hn k a
    obtain ⟨h1, h2, h3⟩ := hL
    let hr : ∀ r, OMA.S_mo_234144.Horn (T.stage r) n k := fun r =>
      ⟨fun {m} f h => (π r).fn m (a.face f h), fun f g h hg => by
        rw [a.nat f g h hg, (π r).nat]⟩
    have cond : ∀ r (z : (T.stage r).obj n), OMA.S_mo_234144.Fills (hr r) z →
        ∀ m (f : OMA.S_mo_234144.SimplexMap m n) (h : OMA.S_mo_234144.InHorn k f),
          (T.stage r).res f z = (T.down r).fn m ((hr (r + 1)).face f h) := by
      intro r z hz m f h
      rw [hz m f h]
      exact (h1 m (a.face f h) r).symm
    let seq : ∀ r, {z // OMA.S_mo_234144.Fills (hr r) z} := fun r => Nat.rec
      (motive := fun r => {z // OMA.S_mo_234144.Fills (hr r) z})
      ⟨Classical.choose (hK0 n hn k (hr 0)), Classical.choose_spec (hK0 n hn k (hr 0))⟩
      (fun r prev => ⟨Classical.choose (hF r n hn k (hr (r + 1)) prev.1 (cond r prev.1 prev.2)),
        (Classical.choose_spec (hF r n hn k (hr (r + 1)) prev.1 (cond r prev.1 prev.2))).1⟩) r
    have hd : ∀ r, (T.down r).fn n (seq (r + 1)).1 = (seq r).1 := fun r =>
      (Classical.choose_spec (hF r n hn k (hr (r + 1)) (seq r).1 (cond r (seq r).1 (seq r).2))).2
    obtain ⟨y, hy⟩ := h2 n (fun r => (seq r).1) hd
    refine ⟨y, fun m f h => h3 m _ _ fun r => ?_⟩
    rw [(π r).nat, hy r]
    exact (seq r).2 m f h
