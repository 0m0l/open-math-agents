import OMAStatements.S_mo_288559

open OMA.S_mo_288559

namespace OMA.P_mo_288559

theorem nsmul_add_left (G : AbGroup) (a b : Nat) (x : G.carrier) :
    nsmul G (a + b) x = G.add (nsmul G a x) (nsmul G b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (G.zero_add _).symm
  | succ n ih =>
    rw [Nat.succ_add]
    show G.add x (nsmul G (n + b) x) = G.add (G.add x (nsmul G n x)) (nsmul G b x)
    rw [ih, G.add_assoc]

theorem nsmul_mul (G : AbGroup) (k N : Nat) (x : G.carrier) :
    nsmul G k (nsmul G N x) = nsmul G (k * N) x := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    show G.add (nsmul G N x) (nsmul G n (nsmul G N x)) = _
    rw [ih, ← nsmul_add_left, Nat.succ_mul, Nat.add_comm (n * N) N]

theorem nsmul_add (G : AbGroup) (N : Nat) (x y : G.carrier) :
    nsmul G N (G.add x y) = G.add (nsmul G N x) (nsmul G N y) := by
  induction N with
  | zero => exact (G.zero_add _).symm
  | succ n ih =>
    show G.add (G.add x y) (nsmul G n (G.add x y)) =
      G.add (G.add x (nsmul G n x)) (G.add y (nsmul G n y))
    rw [ih, G.add_assoc, G.add_assoc]
    congr 1
    rw [← G.add_assoc, ← G.add_assoc, G.add_comm y (nsmul G n x)]

theorem hom_nsmul {G H : AbGroup} (f : AbHom G H) (N : Nat) (x : G.carrier) :
    f.toFun (nsmul G N x) = nsmul H N (f.toFun x) := by
  induction N with
  | zero => exact f.map_zero
  | succ n ih =>
    show f.toFun (G.add x (nsmul G n x)) = H.add (f.toFun x) (nsmul H n (f.toFun x))
    rw [f.map_add, ih]

theorem part1 (C : CoarseModuliPic) (N : Nat) (hN : HasUniformStabBound C N)
    (L : C.PicStack.carrier) :
    ∃ L_M : C.PicM.carrier, C.pullback.toFun L_M = nsmul C.PicStack N L ∧
      ∀ L_M' : C.PicM.carrier, C.pullback.toFun L_M' = nsmul C.PicStack N L → L_M' = L_M := by
  obtain ⟨L_M, hL⟩ := (C.descent_iff (nsmul C.PicStack N L)).2 (fun x => by
    rw [hom_nsmul]; exact hN.2 x _)
  exact ⟨L_M, hL, fun L' h => C.pullback_injective _ _ (h.trans hL.symm)⟩

instance decEqM11 : DecidableEq m11Pic.PicStack.carrier := inferInstanceAs (DecidableEq (Fin 12))

end OMA.P_mo_288559

open OMA.P_mo_288559 in
theorem OMA.solution : type_of% @OMA.S_mo_288559.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro C N hN
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a ha
      refine ⟨1, Nat.one_pos, ?_⟩
      have : a = C.PicM.zero :=
        C.pullback_injective _ _ (ha.trans C.pullback.map_zero.symm)
      show C.PicM.add a C.PicM.zero = C.PicM.zero
      rw [C.PicM.add_zero, this]
    · intro b
      obtain ⟨a, ha, _⟩ := part1 C N hN b
      exact ⟨N, hN.1, a, ha⟩
    · intro L₁ L₂ M₁ M₂ h1 h2
      rw [C.pullback.map_add, h1, h2, nsmul_add]
  · refine ⟨?_, ⟨PUnit.unit, ?_⟩, ⟨?_, ?_⟩⟩
    · have aux : ∀ k, k < 12 → 0 < k →
          ¬ (m11Pic.pullback.toFun PUnit.unit = nsmul m11Pic.PicStack k hodgeClassM11) := by
        decide
      intro k hk hk2 ⟨u, h⟩
      exact aux k hk2 hk h
    · decide
    · intro a _
      exact ⟨1, Nat.one_pos, rfl⟩
    · have aux2 : ∀ n (hn : n < 12),
          m11Pic.pullback.toFun PUnit.unit = nsmul m11Pic.PicStack 12 (⟨n, hn⟩ : Fin 12) := by
        decide
      intro b
      refine ⟨12, by decide, PUnit.unit, ?_⟩
      exact aux2 b.val b.isLt
  · intro C S N L_M L h k
    have h1 : C.pullback.toFun (nsmul C.PicM k L_M) = nsmul C.PicStack (k * N) L := by
      rw [hom_nsmul, h, nsmul_mul]
    refine ⟨h1, ?_⟩
    rw [← h1]
    exact ⟨S.secPullback _⟩
