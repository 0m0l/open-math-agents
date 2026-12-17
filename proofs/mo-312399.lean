import OMAStatements.S_mo_312399
import Mathlib

-- Problem: mo-312399
-- Upstream: https://mathoverflow.net/questions/312399
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_312399
open OMA.S_mo_312399

def mass {n m : ℕ} (q : Fin n → Fin m) (f : Fin n → ℕ) (y : Fin m) :=
  ∑ x, if q x = y then f x else 0

lemma total {n m : ℕ} (q : Fin n → Fin m) (f : Fin n → ℕ) :
    ∑ y, mass q f y = ∑ x, f x := by
  unfold mass
  rw [Finset.sum_comm]
  simp

lemma count (G : DualGraph) (v : Fin G.n) :
    G.deg v = ∑ e, ((if G.s e = v then 1 else 0) +
      (if G.t e = v then 1 else 0)) := by
  simp only [DualGraph.deg, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

lemma handshake (G : DualGraph) : ∑ v, G.deg v = 2 * G.m := by
  simp_rw [count]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, mul_comm]

lemma splitSum {n : ℕ} (a : Fin n) (f : Fin n → ℕ) :
    ∑ x, f x = f a + ∑ x : {x // x ≠ a}, f x := by
  rw [Fintype.sum_eq_add_sum_compl a f]
  congr 1
  exact Finset.sum_subtype _ (by simp) f

variable {G H : DualGraph} {g : ℕ}

lemma common (hg : G.IsStable g) (a : Fin G.m)
    (q : Fin G.n → Fin H.n) (sur : Function.Surjective q)
    (eq : q (G.s a) = q (G.t a))
    (E : {e // e ≠ a} ≃ Fin H.m)
    (he : ∀ e, H.s (E e) = q (G.s e.val) ∧ H.t (E e) = q (G.t e.val)) :
    0 < H.n ∧
    (∀ u v : Fin H.n, Relation.ReflTransGen
      (fun x y => ∃ e, (H.s e = x ∧ H.t e = y) ∨ (H.s e = y ∧ H.t e = x)) u v) ∧
    H.m + 1 = G.m ∧
    ∀ y, mass q G.deg y = (if q (G.s a) = y then 2 else 0) + H.deg y := by
  refine ⟨(q (G.s a)).pos, ?_, ?_, ?_⟩
  · intro u v
    obtain ⟨x, rfl⟩ := sur u
    obtain ⟨z, rfl⟩ := sur v
    have path := hg.2.1 x z
    induction path with
    | refl => exact .refl
    | @tail b c _ h ih =>
      apply ih.trans
      obtain ⟨e, h⟩ := h
      by_cases ha : e = a
      · subst e
        have hbc : q b = q c := by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact eq | exact eq.symm
        rw [hbc]
      · apply Relation.ReflTransGen.single
        refine ⟨E ⟨e, ha⟩, ?_⟩
        rw [(he _).1, (he _).2]
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · have h := splitSum a (fun _ => 1)
    rw [Fintype.sum_equiv E _ (fun _ => 1) (by simp)] at h
    simpa [add_comm] using h.symm
  · intro y
    have key : mass q G.deg y = ∑ e, ((if q (G.s e) = y then 1 else 0) +
        (if q (G.t e) = y then 1 else 0)) := by
      unfold mass
      have ind (x : Fin G.n) : (if q x = y then G.deg x else 0) = (if q x = y then 1 else 0) * G.deg x := by simp
      simp_rw [ind, count, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    rw [key, splitSum a, eq, count]
    congr 1
    · split <;> simp
    · apply Fintype.sum_equiv E
      intro e
      rw [(he e).1, (he e).2]


lemma existsContract (G : DualGraph) (a : Fin G.m) : ∃ H, G.ContractsAt a H := by
  let E := Fintype.equivFin {e // e ≠ a}
  by_cases h : G.s a = G.t a
  · refine ⟨⟨G.n, _, fun e => G.s (E.symm e).val, fun e => G.t (E.symm e).val,
        fun v => if v = G.s a then G.w v + 1 else G.w v⟩,
        Or.inl ⟨h, Equiv.refl _, E, ?_, fun _ => rfl⟩⟩
    intro e
    simp
  · let V := Fintype.equivFin {v // v ≠ G.t a}
    let r : Fin G.n → {v // v ≠ G.t a} :=
      fun v => if hv : v = G.t a then ⟨G.s a,h⟩ else ⟨v,hv⟩
    let q := fun v => V (r v)
    refine ⟨⟨_, _, fun e => q (G.s (E.symm e).val), fun e => q (G.t (E.symm e).val),
        fun y => if y = q (G.s a) then G.w (G.s a) + G.w (G.t a) else G.w (V.symm y).val⟩,
        Or.inr ⟨h, q, E, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro y
      refine ⟨(V.symm y).val, ?_⟩
      simp [q, r, (V.symm y).property]
    · simp [q, r, h]
    · intro x y he
      simp only [q, V.injective.eq_iff, r] at he
      split at he <;> split at he <;> simp only [Subtype.mk.injEq] at he <;> grind
    · intro e
      simp
    · simp
    · intro v hs ht
      simp [q, r, h, hs, ht]


def Good (G : DualGraph) := ∀ v, 1 ≤ G.w v

lemma preserve (hg : G.IsStable g) (hc : G.ContractsTo H) :
    (H.IsStable g ∧ H.m + 1 = G.m) ∧ (Good G → Good H) := by
  obtain ⟨a, hc⟩ := hc
  have gen := hg.2.2.1
  have st := hg.2.2.2
  rcases hc with ⟨h,V,E,he,hw⟩ | ⟨h,q,E,sur,eq,fib,he,hw,other⟩
  · obtain ⟨hn, conn, hm, deg⟩ := common hg a V V.surjective (congrArg V h) E he
    refine ⟨⟨⟨hn, conn, ?_, ?_⟩, hm⟩, ?_⟩
    · have nv := Fintype.card_congr V
      simp only [Fintype.card_fin] at nv
      have sw : ∑ y, H.w y = (∑ x, G.w x) + 1 := by
        rw [← Equiv.sum_comp V H.w]
        have hh (x) : H.w (V x) = G.w x + (if x = G.s a then 1 else 0) := by
          rw [hw]
          split <;> simp
        simp_rw [hh]
        simp [Finset.sum_add_distrib]
      omega
    · intro y
      obtain ⟨x,rfl⟩ := V.surjective y
      have d := deg (V x)
      simp [mass] at d
      rw [hw]
      have := st x
      by_cases hx : x = G.s a
      · subst x
        simp at d ⊢
        omega
      · simp [hx, Ne.symm hx] at d ⊢
        omega
    · intro good y
      obtain ⟨x,rfl⟩ := V.surjective y
      rw [hw]
      have := good x
      split <;> omega
  · obtain ⟨hn, conn, hm, deg⟩ := common hg a q sur eq E he
    have pair (f : Fin G.n → ℕ) :
        mass q f (q (G.s a)) = f (G.s a) + f (G.t a) := by
      have aux (x) : (if q x = q (G.s a) then f x else 0) =
          (if x = G.s a then f x else 0) + (if x = G.t a then f x else 0) := by
        by_cases hx : x = G.s a
        · simp [hx, h]
        by_cases ht : x = G.t a
        · simp [ht, h.symm, eq]
        have ne : q x ≠ q (G.s a) := by
          intro e
          have := fib _ _ e
          tauto
        simp [hx, ht, ne]
      unfold mass
      simp_rw [aux]
      simp [Finset.sum_add_distrib]
    have single (y) (hy : q (G.s a) ≠ y) :
        ∃ x, H.w y = G.w x ∧ ∀ f, mass q f y = f x := by
      obtain ⟨x,rfl⟩ := sur y
      have hs : x ≠ G.s a := by grind
      have ht : x ≠ G.t a := by grind
      refine ⟨x, other x hs ht, ?_⟩
      have iff (z) : q z = q x ↔ z = x := by
        constructor
        · intro e
          have := fib _ _ e
          tauto
        · exact congrArg q
      intro f
      simp [mass, iff]
    have mw (y) : mass q G.w y = H.w y := by
      by_cases hy : q (G.s a) = y
      · subst y
        rw [pair, hw]
      obtain ⟨x,hx,sx⟩ := single y hy
      rw [sx, hx]
    refine ⟨⟨⟨hn, conn, ?_, ?_⟩, hm⟩, ?_⟩
    · have sw := total q G.w
      simp_rw [mw] at sw
      have nv := total q (fun _ => 1)
      have mm (y) : mass q (fun _ => 1) y = 1 + (if q (G.s a) = y then 1 else 0) := by
        by_cases hy : q (G.s a) = y
        · subst y
          simp [pair]
        obtain ⟨x,_,sx⟩ := single y hy
        simp [sx, hy]
      simp_rw [mm] at nv
      simp [Finset.sum_add_distrib] at nv
      omega
    · intro y
      have d := deg y
      rw [← mw]
      by_cases hy : q (G.s a) = y
      · subst y
        simp [pair] at d ⊢
        have := st (G.s a)
        have := st (G.t a)
        omega
      obtain ⟨x,_,sx⟩ := single y hy
      simp [sx, hy] at d
      rw [sx, ← d]
      exact st x
    · intro good y
      rw [← mw]
      by_cases hy : q (G.s a) = y
      · subst y
        rw [pair]
        exact le_trans (good _) (Nat.le_add_right _ _)
      obtain ⟨x,_,sx⟩ := single y hy
      rw [sx]
      exact good x


lemma chain (hg : G.IsStable g) (hc : Relation.ReflTransGen DualGraph.ContractsTo G H)
    (good : Good G) : H.IsStable g ∧ Good H := by
  induction hc with
  | refl => exact ⟨hg,good⟩
  | tail _ h ih =>
    have p := preserve ih.1 h
    exact ⟨p.1.1,p.2 ih.2⟩

lemma exampleTwo (hg : 2 ≤ g) :
    ∃ G : DualGraph, G.IsStable g ∧ G.m = 2 ∧ ∃ v, G.w v = 0 := by
  let G : DualGraph := ⟨2,2,fun _ => 0,id,fun v => if v = 0 then 0 else g - 1⟩
  refine ⟨G, ⟨by simp [G], ?_, ?_, ?_⟩, rfl, 0, rfl⟩
  · intro u v
    change Fin 2 at u v
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨1, Or.inl ⟨rfl,rfl⟩⟩
    · exact .single ⟨1, Or.inr ⟨rfl,rfl⟩⟩
    · exact .refl
  · simp [G, Fin.sum_univ_two]
    omega
  · intro v
    rw [count]
    change Fin 2 at v
    fin_cases v <;> simp [G, Fin.sum_univ_two]
    omega

lemma exampleZero (hg : 2 ≤ g) :
    ∃ G : DualGraph, G.IsStable g ∧ G.m = 0 ∧ ∀ v, 1 ≤ G.w v := by
  let G : DualGraph := ⟨1,0,fun _ => 0,fun _ => 0,fun _ => g⟩
  refine ⟨G, ⟨by simp [G], ?_, ?_, ?_⟩, rfl, fun _ => Nat.le_trans (by decide : 1 ≤ 2) hg⟩
  · intro u v
    have e : u = v := Subsingleton.elim (α := Fin 1) u v
    subst v
    exact .refl
  · simp [G, add_comm]
  · intro v
    change 2 < 2 * g + G.deg v
    omega

end OMA.Aux_mo_312399

open OMA.Aux_mo_312399 in
theorem OMA.solution : type_of% @OMA.S_mo_312399.main := by
  intro g hg
  refine ⟨?_, ?_, ?_, ?_, exampleTwo hg, exampleZero hg⟩
  · intro G h
    have b : ∑ _v : Fin G.n, 3 ≤ ∑ v, (2 * G.w v + G.deg v) :=
      Finset.sum_le_sum fun v _ => h.2.2.2 v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, handshake] at b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at b
    have := h.2.2.1
    omega
  · intro G h
    exact ⟨existsContract G, fun _ hc => (preserve h hc).1⟩
  · intro G H h hc good
    exact (chain h hc good).2
  · rintro G h ⟨v,hv⟩
    have d := h.2.2.2 v
    rw [hv] at d
    have b : G.deg v ≤ ∑ x, G.deg x :=
      Finset.single_le_sum (f := G.deg) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rw [handshake] at b
    omega

