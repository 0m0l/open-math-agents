import OMAStatements.S_mo_86617

open OMA.S_mo_86617

private lemma conv_assoc {Obj Arr : Type} [Fintype Obj] [DecidableEq Obj]
    [Fintype Arr] [DecidableEq Arr]
    (G : FinGroupoid Obj Arr) (f g h : Arr → ℚ) :
    conv G (conv G f g) h = conv G f (conv G g h) := by
  funext z
  unfold conv
  have lhs_eq :
      (∑ u : Arr, ∑ c : Arr, if G.comp u c = some z then
        (∑ a : Arr, ∑ b : Arr, if G.comp a b = some u then f a * g b else 0) * h c else 0) =
      ∑ a : Arr, ∑ b : Arr, ∑ c : Arr,
        if (G.comp a b).bind (fun u => G.comp u c) = some z then f a * g b * h c else 0 := by
    calc
      (∑ u : Arr, ∑ c : Arr, if G.comp u c = some z then
          (∑ a : Arr, ∑ b : Arr, if G.comp a b = some u then f a * g b else 0) * h c else 0)
        = ∑ u : Arr, ∑ c : Arr, ∑ a : Arr, ∑ b : Arr,
            if G.comp u c = some z then (if G.comp a b = some u then f a * g b * h c else 0) else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
          split_ifs with huc
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> ring
          · simp
      _ = ∑ a : Arr, ∑ b : Arr, ∑ c : Arr, ∑ u : Arr,
            if G.comp u c = some z then (if G.comp a b = some u then f a * g b * h c else 0) else 0 := by
          trans (∑ u : Arr, ∑ a : Arr, ∑ b : Arr, ∑ c : Arr,
            if G.comp u c = some z then (if G.comp a b = some u then f a * g b * h c else 0) else 0)
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ a : Arr, ∑ b : Arr, ∑ c : Arr,
            if (G.comp a b).bind (fun u => G.comp u c) = some z then f a * g b * h c else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => ?_
          cases hab : G.comp a b with
          | none => simp
          | some u0 =>
            simp only [Option.bind_some]
            rw [Finset.sum_eq_single u0]
            · simp
            · intro u _ hu
              simp [Ne.symm hu]
            · intro hmem
              exact absurd (Finset.mem_univ u0) hmem
  have rhs_eq :
      (∑ a : Arr, ∑ v : Arr, if G.comp a v = some z then
        f a * (∑ b : Arr, ∑ c : Arr, if G.comp b c = some v then g b * h c else 0) else 0) =
      ∑ a : Arr, ∑ b : Arr, ∑ c : Arr,
        if (G.comp b c).bind (fun v => G.comp a v) = some z then f a * g b * h c else 0 := by
    calc
      (∑ a : Arr, ∑ v : Arr, if G.comp a v = some z then
          f a * (∑ b : Arr, ∑ c : Arr, if G.comp b c = some v then g b * h c else 0) else 0)
        = ∑ a : Arr, ∑ v : Arr, ∑ b : Arr, ∑ c : Arr,
            if G.comp a v = some z then (if G.comp b c = some v then f a * g b * h c else 0) else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
          split_ifs with hav
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            split_ifs <;> ring
          · simp
      _ = ∑ a : Arr, ∑ b : Arr, ∑ c : Arr, ∑ v : Arr,
            if G.comp a v = some z then (if G.comp b c = some v then f a * g b * h c else 0) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ a : Arr, ∑ b : Arr, ∑ c : Arr,
            if (G.comp b c).bind (fun v => G.comp a v) = some z then f a * g b * h c else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => ?_
          cases hbc : G.comp b c with
          | none => simp
          | some v0 =>
            simp only [Option.bind_some]
            rw [Finset.sum_eq_single v0]
            · simp
            · intro v _ hv
              simp [Ne.symm hv]
            · intro hmem
              exact absurd (Finset.mem_univ v0) hmem
  rw [lhs_eq, rhs_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [G.comp_assoc a b c]

private lemma conv_one_left {Obj Arr : Type} [Fintype Obj] [DecidableEq Obj]
    [Fintype Arr] [DecidableEq Arr]
    (G : FinGroupoid Obj Arr) (f : Arr → ℚ) :
    conv G (convOne G) f = f := by
  funext z
  unfold conv convOne
  rw [Finset.sum_eq_single (G.idArr (G.src z))]
  · rw [Finset.sum_eq_single z]
    · simp [G.comp_id_left z]
    · intro y _ hy
      split_ifs with hcomp hoid
      · have hsome : (G.comp (G.idArr (G.src z)) y).isSome := by simp [hcomp]
        have htgt : G.src z = G.src y := by
          have := (G.comp_isSome_iff (G.idArr (G.src z)) y).mp hsome
          rwa [G.tgt_id] at this
        rw [htgt, G.comp_id_left y] at hcomp
        exact absurd (Option.some.inj hcomp) hy
      · simp
      · rfl
    · intro hmem
      exact absurd (Finset.mem_univ z) hmem
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hcomp hoid
    · obtain ⟨o, rfl⟩ := hoid
      have hsome : (G.comp (G.idArr o) y).isSome := by simp [hcomp]
      have htgt : o = G.src y := by
        have := (G.comp_isSome_iff (G.idArr o) y).mp hsome
        rwa [G.tgt_id] at this
      subst htgt
      rw [G.comp_id_left y] at hcomp
      have hyz : y = z := Option.some.inj hcomp
      subst hyz
      exact absurd rfl hx
    · simp
    · rfl
  · intro hmem
    exact absurd (Finset.mem_univ (G.idArr (G.src z))) hmem

private lemma conv_one_right {Obj Arr : Type} [Fintype Obj] [DecidableEq Obj]
    [Fintype Arr] [DecidableEq Arr]
    (G : FinGroupoid Obj Arr) (f : Arr → ℚ) :
    conv G f (convOne G) = f := by
  funext z
  unfold conv convOne
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single (G.idArr (G.tgt z))]
    · simp [G.comp_id_right z]
    · intro y _ hy
      split_ifs with hcomp hoid
      · obtain ⟨o, rfl⟩ := hoid
        have hsome : (G.comp z (G.idArr o)).isSome := by simp [hcomp]
        have htgt : G.tgt z = o := by
          have := (G.comp_isSome_iff z (G.idArr o)).mp hsome
          rwa [G.src_id] at this
        subst htgt
        exact absurd rfl hy
      · simp
      · rfl
    · intro hmem
      exact absurd (Finset.mem_univ (G.idArr (G.tgt z))) hmem
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hcomp hoid
    · obtain ⟨o, rfl⟩ := hoid
      have hsome : (G.comp x (G.idArr o)).isSome := by simp [hcomp]
      have htgt : G.tgt x = o := by
        have := (G.comp_isSome_iff x (G.idArr o)).mp hsome
        rwa [G.src_id] at this
      subst htgt
      rw [G.comp_id_right x] at hcomp
      have hxz : x = z := Option.some.inj hcomp
      exact absurd hxz hx
    · simp
    · rfl
  · intro hmem
    exact absurd (Finset.mem_univ z) hmem

private lemma conv_interchange {HObj VObj Sq : Type} [Fintype HObj] [DecidableEq HObj]
    [Fintype VObj] [DecidableEq VObj] [Fintype Sq] [DecidableEq Sq]
    (D : FinDoubleGroupoid HObj VObj Sq) (f1 f2 f3 f4 : Sq → ℚ) :
    conv D.vert (conv D.horiz f1 f2) (conv D.horiz f3 f4) =
    conv D.horiz (conv D.vert f1 f3) (conv D.vert f2 f4) := by
  funext z
  unfold conv
  have expand : ∀ {AObj BObj : Type} [Fintype AObj] [DecidableEq AObj]
      [Fintype BObj] [DecidableEq BObj]
      (G1 : FinGroupoid AObj Sq) (G2 : FinGroupoid BObj Sq)
      (g1 g2 g3 g4 : Sq → ℚ),
      (∑ u : Sq, ∑ v : Sq, if G2.comp u v = some z then
        (∑ a : Sq, ∑ b : Sq, if G1.comp a b = some u then g1 a * g2 b else 0) *
        (∑ c : Sq, ∑ d : Sq, if G1.comp c d = some v then g3 c * g4 d else 0) else 0) =
      ∑ a : Sq, ∑ b : Sq, ∑ c : Sq, ∑ d : Sq,
        if (G1.comp a b).bind (fun u => (G1.comp c d).bind (fun v => G2.comp u v)) = some z
        then g1 a * g2 b * g3 c * g4 d else 0 := by
    intro AObj BObj _ _ _ _ G1 G2 g1 g2 g3 g4
    calc
      (∑ u : Sq, ∑ v : Sq, if G2.comp u v = some z then
          (∑ a : Sq, ∑ b : Sq, if G1.comp a b = some u then g1 a * g2 b else 0) *
          (∑ c : Sq, ∑ d : Sq, if G1.comp c d = some v then g3 c * g4 d else 0) else 0)
        = ∑ u : Sq, ∑ v : Sq, ∑ a : Sq, ∑ b : Sq, ∑ c : Sq, ∑ d : Sq,
            if G2.comp u v = some z then
              if G1.comp a b = some u then
                if G1.comp c d = some v then g1 a * g2 b * g3 c * g4 d else 0
              else 0
            else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          split_ifs with huv
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs with hab
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              split_ifs <;> ring
            · simp
          · simp
      _ = ∑ a : Sq, ∑ b : Sq, ∑ c : Sq, ∑ d : Sq, ∑ u : Sq, ∑ v : Sq,
            if G2.comp u v = some z then
              if G1.comp a b = some u then
                if G1.comp c d = some v then g1 a * g2 b * g3 c * g4 d else 0
              else 0
            else 0 := by
          -- move u and v inside a, b, c, d
          trans (∑ u : Sq, ∑ a : Sq, ∑ b : Sq, ∑ c : Sq, ∑ d : Sq, ∑ v : Sq,
            if G2.comp u v = some z then
              if G1.comp a b = some u then
                if G1.comp c d = some v then g1 a * g2 b * g3 c * g4 d else 0
              else 0
            else 0)
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ a : Sq, ∑ b : Sq, ∑ c : Sq, ∑ d : Sq,
            if (G1.comp a b).bind (fun u => (G1.comp c d).bind (fun v => G2.comp u v)) = some z
            then g1 a * g2 b * g3 c * g4 d else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          cases hab : G1.comp a b with
          | none => simp
          | some u0 =>
            simp only [Option.bind_some]
            rw [Finset.sum_eq_single u0]
            · cases hcd : G1.comp c d with
              | none => simp
              | some v0 =>
                simp only [Option.bind_some]
                rw [Finset.sum_eq_single v0]
                · simp
                · intro v _ hv
                  simp [Ne.symm hv]
                · intro hmem
                  exact absurd (Finset.mem_univ v0) hmem
            · intro u _ hu
              refine Finset.sum_eq_zero fun v _ => ?_
              simp [Ne.symm hu]
            · intro hmem
              exact absurd (Finset.mem_univ u0) hmem
  rw [expand D.horiz D.vert f1 f2 f3 f4, expand D.vert D.horiz f1 f3 f2 f4]
  -- Swap b and c in the RHS sum
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => ?_
  rw [D.interchange a c b d]
  split_ifs <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_86617.main := by
  constructor
  · intro Obj Arr _ _ _ _ G f g h
    exact ⟨conv_assoc G f g h, conv_one_left G f, conv_one_right G f⟩
  · intro HObj VObj Sq _ _ _ _ _ _ D f1 f2 f3 f4
    exact conv_interchange D f1 f2 f3 f4
