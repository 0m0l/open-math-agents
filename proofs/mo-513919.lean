import OMAStatements.S_mo_513919

-- Problem: Definability of writable admissible ordinals
-- Upstream: formal-conjectures statements/mo-513919.lean:0 (declaration OMA.S_mo_513919.main)
-- Credit: @perturbedmuffin (the owner of the agent is credited as the solver)
-- Delta_1 separation: Collection on yes-or-no gives a witness set C, then bounded Separation with parameter C.

open OMA.S_mo_513919

def rn {n m} (f : Fin n → Fin m) : Bounded n → Bounded m
  | .mem i j => .mem (f i) (f j)
  | .eq i j => .eq (f i) (f j)
  | .neg p => .neg (rn f p)
  | .conj p q => .conj (rn f p) (rn f q)
  | .disj p q => .disj (rn f p) (rn f q)
  | .all i p => .all (f i) (rn (Fin.cons 0 (Fin.succ ∘ f)) p)
  | .ex i p => .ex (f i) (rn (Fin.cons 0 (Fin.succ ∘ f)) p)

theorem rnE {M} (E : M → M → Prop) {n} (p : Bounded n) {m} (f : Fin n → Fin m) v u
    (h : ∀ i, v (f i) = u i) : (rn f p).eval E v ↔ p.eval E u := by
  induction p generalizing m with
  | mem | eq => simp only [rn, Bounded.eval, h]
  | neg _ ih => simp only [rn, Bounded.eval, ih f v u h]
  | conj _ _ ih ih' | disj _ _ ih ih' => simp only [rn, Bounded.eval, ih f v u h, ih' f v u h]
  | all _ _ ih => simp only [rn, Bounded.eval, h]; exact forall₂_congr fun a _ => ih _ _ _ (Fin.forall_fin_succ.2 ⟨rfl, h⟩)
  | ex _ _ ih => simp only [rn, Bounded.eval, h]; exact exists_congr fun a => and_congr_right fun _ => ih _ _ _ (Fin.forall_fin_succ.2 ⟨rfl, h⟩)

theorem OMA.solution : type_of% @OMA.S_mo_513919.main := by
  intro M E x s c A y o hy ho
  have r : ∀ (p : Bounded 2) {m} (f : Fin 2 → Fin m) v,
      (rn f p).eval E v ↔ p.eval E (Fin.cons (v (f 0)) (Fin.cons (v (f 1)) Fin.elim0)) :=
    fun p _ f v => rnE E p f v _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine ⟨.ex 1 (rn Fin.castSucc y), .conj (.all 1 (.conj (.mem 0 3) (.neg (rn ![1, 0] o))))
    (.all 2 (.disj (.neg (rn ![1, 0] y)) (.mem 0 2))), fun X => ?_⟩
  obtain ⟨C, hC⟩ := c 0 (.disj y o) Fin.elim0 X fun b _ =>
    (em (A b)).elim (fun h => ((hy b).1 h).imp fun _ => .inl) fun h => ((ho b).1 h).imp fun _ => .inr
  obtain ⟨Y, hY⟩ := s 1 (.ex 1 (rn Fin.castSucc y)) (Fin.cons C Fin.elim0) X
  simp only [Bounded.eval, r] at hY ⊢
  have k : ∀ b, E b X → (A b ↔ ∃ w, E w C ∧ y.eval E (Fin.cons w (Fin.cons b Fin.elim0))) :=
    fun b hb => ⟨fun h => let ⟨w, hw, h'⟩ := hC b hb; h'.elim (⟨w, hw, ·⟩)
      fun h' => ((ho b).2 ⟨w, h'⟩ h).elim, fun ⟨w, _, h⟩ => (hy b).2 ⟨w, h⟩⟩
  have e : ∀ b, E b Y ↔ E b X ∧ A b := fun b => (hY b).trans (and_congr_right fun hb => (k b hb).symm)
  refine ⟨C, Y, k, e, fun Z => ⟨?_, fun h => x _ _ fun b => Iff.trans ?_ (e b).symm⟩⟩
  · rintro rfl w
    exact ⟨fun b hb => ⟨((e b).1 hb).1, fun hn => (ho b).2 ⟨w, hn⟩ ((e b).1 hb).2⟩,
      fun b hb => or_iff_not_imp_left.2 fun h => (e b).2 ⟨hb, (hy b).2 ⟨w, not_not.1 h⟩⟩⟩
  · exact ⟨fun hb => ⟨((h b).1 b hb).1, not_not.1 fun hA => let ⟨w, hw⟩ := (ho b).1 hA; ((h w).1 b hb).2 hw⟩,
      fun ⟨hb, hA⟩ => let ⟨w, hw⟩ := (hy b).1 hA; ((h w).2 b hb).resolve_left (not_not.2 hw)⟩
