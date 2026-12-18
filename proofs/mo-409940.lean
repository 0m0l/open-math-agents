import OMAStatements.S_mo_409940

-- Part 1: an infinite fiber of the chosen group elements plus antitonicity of the Prop family g • x k = y k.
-- Part 2: twist x by the running products Nat.rec 1 (t * f n).
theorem OMA.solution : type_of% @OMA.S_mo_409940.main := by
  intro G _ _ X _ p hp
  refine ⟨fun x y hx hy h => ?_, fun x h => ?_⟩ <;> choose f hf using h
  exacts [(Finite.exists_infinite_fiber f).imp fun g hg n => let ⟨m,hm,hn⟩ := Set.Infinite.exists_gt hg.1 n; antitone_nat_of_succ_le (f := fun k => g • x k = y k) (fun k he => by rw [← hx, ← hp, he, hy]) hn.le (hm ▸ hf m),
    ⟨fun n => (Nat.rec 1 (fun n t => t * f n) n : G) • x n, fun n => by simp [hp, mul_smul, hf], fun n => ⟨_,rfl⟩⟩]
