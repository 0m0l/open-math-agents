import OMAReductions.R_mo_120211_R1
open Set
open scoped BigOperators Classical
namespace MO120211
open OMA.S_mo_120211 (Point Edge Planar IsFlow)
noncomputable instance edgeFintype {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (Edge G) :=
  Fintype.ofFinite (Edge G)
def q47 {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : G.Adj u v) : Edge G :=
  if hlt : u < v then ⟨(u, v), hlt, h⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) (G.ne_of_adj h).symm, h.symm⟩
noncomputable def q94 {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Edge G → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x v := ∑ e : Edge G, if v = e.val.1 ∨ v = e.val.2 then x e else 0
  map_add' x y := by
    ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp
  map_smul' c x := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp
noncomputable def q58 {n : ℕ} (G : SimpleGraph (Fin n)) :
    Submodule (ZMod 2) (Edge G → ZMod 2) :=
  LinearMap.ker (q94 G)
lemma q144 {n : ℕ} {G : SimpleGraph (Fin n)} {x : Edge G → ZMod 2} :
    x ∈ q58 G ↔ IsFlow x := by
  simp only [q58, LinearMap.mem_ker, q94, LinearMap.coe_mk, AddHom.coe_mk,
    IsFlow, funext_iff, Pi.zero_apply]
lemma q166 {n : ℕ} (G : SimpleGraph (Fin n)) (e : Edge G) (v : Fin n) :
    q94 G (Pi.single e (1 : ZMod 2)) v =
      (if v = e.val.1 then 1 else 0) + (if v = e.val.2 then 1 else 0) := by
  simp only [q94, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single e]
  · simp only [Pi.single_eq_same]
    have hne : e.val.1 ≠ e.val.2 := e.2.1.ne
    by_cases h1 : v = e.val.1
    · subst h1; simp [hne]
    · by_cases h2 : v = e.val.2
      · subst h2; simp [h1]
      · simp [h1, h2]
  · intro f _ hfe
    simp [Pi.single_eq_of_ne hfe]
  · intro he; exact absurd (Finset.mem_univ e) he
noncomputable def q145 {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (G.ConnectedComponent → ZMod 2) where
  toFun y C := ∑ v ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = C), y v
  map_add' y₁ y₂ := by ext C; simp [Finset.sum_add_distrib]
  map_smul' c y := by ext C; simp [Finset.mul_sum]
lemma q158 {n : ℕ} (G : SimpleGraph (Fin n)) :
    Function.Surjective (q145 G) := by
  intro f
  have hrep : ∀ C : G.ConnectedComponent, ∃ v : Fin n, G.connectedComponentMk v = C :=
    fun C => C.nonempty_supp
  choose rep hrep using hrep
  refine ⟨fun v => if v = rep (G.connectedComponentMk v) then f (G.connectedComponentMk v) else 0, ?_⟩
  ext C
  simp only [q145, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (rep C)]
  · simp [hrep C]
  · intro v hv hne
    have hC : G.connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
    simp [hC, hne]
  · intro hnot
    exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep C⟩)
noncomputable def q176 {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n}, G.Walk u v → (Edge G → ZMod 2)
  | _, _, .nil => 0
  | _, _, .cons h p => Pi.single (q47 h) (1 : ZMod 2) + q176 p
lemma q129 {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (p : G.Walk u v) (w : Fin n),
      q94 G (q176 p) w = (if w = u then 1 else 0) + (if w = v then 1 else 0)
  | u, _, .nil, w => by
    simp only [q176, map_zero, Pi.zero_apply]
    by_cases h : w = u
    · subst h; simp; decide
    · simp [h]
  | u, v, .cons (v := t) h p, w => by
    simp only [q176, map_add, Pi.add_apply, q166, q129 p w]
    have h1 : (if w = (q47 h).val.1 then (1 : ZMod 2) else 0) +
        (if w = (q47 h).val.2 then 1 else 0) =
        (if w = u then 1 else 0) + (if w = t then 1 else 0) := by
      unfold q47
      split_ifs <;> ring
    rw [h1]
    have ht : (if w = t then (1 : ZMod 2) else 0) + (if w = t then 1 else 0) = 0 := by
      split_ifs <;> decide
    calc (if w = u then (1 : ZMod 2) else 0) + (if w = t then 1 else 0) +
          ((if w = t then 1 else 0) + (if w = v then 1 else 0))
        = (if w = u then 1 else 0) + ((if w = t then 1 else 0) + (if w = t then 1 else 0)) +
          (if w = v then 1 else 0) := by ring
      _ = (if w = u then 1 else 0) + (if w = v then 1 else 0) := by rw [ht, add_zero]
lemma q103 {n : ℕ} (G : SimpleGraph (Fin n)) :
    LinearMap.range (q94 G) = LinearMap.ker (q145 G) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    ext C
    simp only [q145, q94, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hsame : G.connectedComponentMk e.val.1 = G.connectedComponentMk e.val.2 :=
      SimpleGraph.ConnectedComponent.eq.mpr e.2.2.reachable
    by_cases hC : G.connectedComponentMk e.val.1 = C
    · have hC2 : G.connectedComponentMk e.val.2 = C := hsame.symm.trans hC
      have h1 : e.val.1 ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = C) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩
      have h2 : e.val.2 ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = C) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2⟩
      have hsub : ∑ v ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = C),
          (if v = e.val.1 ∨ v = e.val.2 then x e else 0) =
          ∑ v ∈ ({e.val.1, e.val.2} : Finset (Fin n)),
          (if v = e.val.1 ∨ v = e.val.2 then x e else 0) := by
        symm
        refine Finset.sum_subset (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption) ?_
        intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [hv.1, hv.2]
      rw [hsub, Finset.sum_pair e.2.1.ne]
      simp only [true_or, or_true, ↓reduceIte]
      have h2z : (2 : ZMod 2) = 0 := rfl
      calc x e + x e = 2 * x e := by ring
        _ = 0 := by rw [h2z, zero_mul]
    · refine Finset.sum_eq_zero fun v hv => ?_
      have hvC : G.connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
      have hv1 : v ≠ e.val.1 := fun h => hC (h ▸ hvC)
      have hv2 : v ≠ e.val.2 := fun h => hC (hsame.trans (h ▸ hvC))
      simp [hv1, hv2]
  · intro y hy
    rw [LinearMap.mem_ker] at hy
    have hrep : ∀ C : G.ConnectedComponent, ∃ r : Fin n, G.connectedComponentMk r = C :=
      fun C => C.nonempty_supp
    choose rep hrep using hrep
    have hwalk : ∀ v : Fin n, G.Walk v (rep (G.connectedComponentMk v)) := fun v =>
      Classical.choice (SimpleGraph.ConnectedComponent.eq.mp (hrep (G.connectedComponentMk v)).symm)
    refine ⟨∑ v : Fin n, y v • q176 (hwalk v), ?_⟩
    rw [map_sum]
    ext w
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, q129,
      mul_add, Finset.sum_add_distrib]
    have hfirst : ∑ v : Fin n, y v * (if w = v then 1 else 0) = y w := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw; simp [Ne.symm hvw]
      · intro h; exact absurd (Finset.mem_univ w) h
    have hsecond : ∑ v : Fin n, y v * (if w = rep (G.connectedComponentMk v) then 1 else 0) = 0 := by
      by_cases hw : ∃ C, w = rep C
      · rcases hw with ⟨C, rfl⟩
        have hcomp : ∀ v : Fin n, rep C = rep (G.connectedComponentMk v) ↔ G.connectedComponentMk v = C := by
          intro v; constructor
          · intro heq
            have h1 := congr_arg G.connectedComponentMk heq
            rw [hrep C, hrep _] at h1
            exact h1.symm
          · intro h; rw [h]
        have hsum : ∑ v : Fin n, y v * (if rep C = rep (G.connectedComponentMk v) then 1 else 0) =
            ∑ v ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = C), y v := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h : G.connectedComponentMk v = C
          · simp [h, (hcomp v).mpr h]
          · simp [h, mt (hcomp v).mp h]
        rw [hsum]
        have := congr_fun hy C
        simpa [q145] using this
      · push Not at hw
        refine Finset.sum_eq_zero fun v _ => ?_
        simp [hw (G.connectedComponentMk v)]
    rw [hfirst, hsecond, add_zero]
theorem q65 {n : ℕ} (G : SimpleGraph (Fin n)) :
    Module.finrank (ZMod 2) (q58 G) + n =
      Fintype.card (Edge G) + Fintype.card G.ConnectedComponent := by
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (q94 G)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (q145 G)
  rw [LinearMap.range_eq_top.mpr (q158 G), finrank_top] at hrn2
  rw [q103 G] at hrn1
  have h1 : Module.finrank (ZMod 2) (Edge G → ZMod 2) = Fintype.card (Edge G) :=
    Module.finrank_pi (ZMod 2)
  have h2 : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
    rw [Module.finrank_pi (ZMod 2), Fintype.card_fin]
  have h3 : Module.finrank (ZMod 2) (G.ConnectedComponent → ZMod 2) =
      Fintype.card G.ConnectedComponent :=
    Module.finrank_pi (ZMod 2)
  change Module.finrank (ZMod 2) (LinearMap.ker (q94 G)) + n =
    Fintype.card (Edge G) + Fintype.card G.ConnectedComponent
  omega
lemma q52 {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    Fintype.card G.ConnectedComponent = 1 := by
  rw [Fintype.card_eq_one_iff]
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨G.connectedComponentMk v₀, fun C => ?_⟩
  obtain ⟨v, hv⟩ := C.nonempty_supp
  rw [← hv, SimpleGraph.ConnectedComponent.eq]
  exact hG.preconnected v v₀
def toC (p : Point) : ℂ := ⟨p.1, p.2⟩
noncomputable def q90 (z w : ℂ) : ℝ :=
  (Complex.log (w / z)).im
lemma q81 (z w : ℂ) : q90 z w = (w / z).arg := by
  simp [q90, Complex.log_im]
lemma q101 {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Complex.exp ((q90 z w : ℂ) * Complex.I) = (w / z) / (‖w / z‖ : ℂ) := by
  have hne : w / z ≠ 0 := div_ne_zero hw hz
  have hnorm_ne : (‖w / z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hne).ne'
  rw [q81, eq_div_iff hnorm_ne, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I (w / z)
lemma q66 {S : ℝ}
    (hexp : Complex.exp ((S : ℂ) * Complex.I) = 1) (hS : |S| < 2 * Real.pi) : S = 0 := by
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, hk⟩
  have hSk : S = (k : ℝ) * (2 * Real.pi) := by
    have h1 : (S : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  have hk0 : k = 0 := by
    rw [hSk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hS
    have hlt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    rcases abs_lt.mp hlt1 with ⟨hl, hr⟩
    have hl' : (-1 : ℤ) < k := by exact_mod_cast hl
    have hr' : k < 1 := by exact_mod_cast hr
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hSk
  exact hSk
def q44 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ ∀ a b u v : Fin n, u ≠ a → u ≠ b → v ≠ a → v ≠ b →
    ∃ P : List (Fin n), P.IsChain G.Adj ∧ P.Nodup ∧
      P.head? = some u ∧ P.getLast? = some v ∧ a ∉ P ∧ b ∉ P
def q104 {n : ℕ} (G : SimpleGraph (Fin n)) (A S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ Disjoint S A ∧ (Finset.univ \ (S ∪ A)).Nonempty ∧
    ∀ u ∈ S, ∀ v : Fin n, G.Adj u v → v ∈ S ∨ v ∈ A
lemma q163 {n : ℕ} {G : SimpleGraph (Fin n)} {A S : Finset (Fin n)}
    (h : q104 G A S) : q104 G A (Finset.univ \ (S ∪ A)) := by
  rcases h with ⟨hS_ne, hdisj, hD_ne, hbd⟩
  refine ⟨hD_ne, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hxA
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hxA)
  · rcases hS_ne with ⟨u, hu⟩
    refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩⟩
    rcases Finset.mem_union.mp hmem with huD | huA
    · exact (Finset.mem_sdiff.mp huD).2 (Finset.mem_union_left _ hu)
    · exact Finset.disjoint_left.mp hdisj hu huA
  · intro u hu v huv
    by_cases hvA : v ∈ A
    · exact Or.inr hvA
    · left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_union.mp hmem with hvS | hvA'
      · rcases hbd v hvS u huv.symm with huS | huA
        · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ huS)
        · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ huA)
      · exact hvA hvA'
lemma q130 {n : ℕ} {G : SimpleGraph (Fin n)} {A S : Finset (Fin n)}
    (hbd : ∀ u ∈ S, ∀ v : Fin n, G.Adj u v → v ∈ S ∨ v ∈ A) :
    ∀ {P : List (Fin n)} {u v : Fin n},
      P.IsChain G.Adj → P.head? = some u → P.getLast? = some v →
      (∀ w ∈ P, w ∉ A) → u ∈ S → v ∈ S
  | [], _, _, _, hh, _, _, _ => by simp at hh
  | [x], u, v, _, hh, hl, _, hu => by
    simp at hh hl; subst hh; subst hl; exact hu
  | x :: y :: t, u, v, hch, hh, hl, havoid, hu => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.isChain_cons_cons] at hch
    have hyA : y ∉ A := havoid y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hyS : y ∈ S := (hbd x hu y hch.1).resolve_right hyA
    have hl' : (y :: t).getLast? = some v := by simpa [List.getLast?_cons_cons] using hl
    exact q130 hbd hch.2 rfl hl'
      (fun w hw => havoid w (List.mem_cons_of_mem _ hw)) hyS
lemma q159 {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (P : List (Fin n)) (u v : Fin n),
      P.IsChain G.Adj → P.head? = some u → P.getLast? = some v →
      ∃ Q : List (Fin n), Q.IsChain G.Adj ∧ Q.Nodup ∧
        Q.head? = some u ∧ Q.getLast? = some v ∧ ∀ w ∈ Q, w ∈ P := by
  intro P
  induction hlen : P.length using Nat.strong_induction_on generalizing P with
  | h k ih =>
    intro u v hch hh hl
    by_cases hnd : P.Nodup
    · exact ⟨P, hch, hnd, hh, hl, fun _ hw => hw⟩
    ·
      cases P with
      | nil => simp at hh
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        by_cases ha : a ∈ t
        ·
          obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
          have hch_suf : (a :: l₂).IsChain G.Adj := by
            have h1 : (a :: l₁ ++ a :: l₂).IsChain G.Adj := by simpa [List.cons_append] using hch
            have h2 := h1.tail
            have hsplit : ((l₁ ++ a :: l₂).drop l₁.length).IsChain G.Adj := h2.drop l₁.length
            simpa [List.drop_left] using hsplit
          have hl_suf : (a :: l₂).getLast? = some v := by
            have hne : a :: l₂ ≠ [] := List.cons_ne_nil _ _
            have : (a :: (l₁ ++ a :: l₂)).getLast? = (a :: l₂).getLast? := by
              rw [← List.cons_append, List.getLast?_append_of_ne_nil _ hne]
            rw [← this]; exact hl
          have hlt : (a :: l₂).length < k := by
            simp only [List.length_cons, List.length_append] at hlen ⊢; omega
          obtain ⟨Q, hQc, hQnd, hQh, hQl, hQsub⟩ := ih (a :: l₂).length hlt (a :: l₂) rfl a v hch_suf rfl hl_suf
          refine ⟨Q, hQc, hQnd, hQh, hQl, fun w hw => ?_⟩
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (hQsub w hw))
        ·
          cases t with
          | nil => exfalso; exact hnd (List.nodup_singleton a)
          | cons b r =>
            rw [List.isChain_cons_cons] at hch
            have hl' : (b :: r).getLast? = some v := by simpa [List.getLast?_cons_cons] using hl
            have hlt : (b :: r).length < k := by simp only [List.length_cons] at hlen ⊢; omega
            obtain ⟨Q, hQc, hQnd, hQh, hQl, hQsub⟩ := ih (b :: r).length hlt (b :: r) rfl b v hch.2 rfl hl'
            refine ⟨a :: Q, ?_, ?_, rfl, ?_, ?_⟩
            · cases hQ : Q with
              | nil => simp [hQ] at hQh
              | cons q₀ qt =>
                rw [hQ] at hQh hQc
                simp only [List.head?_cons, Option.some.injEq] at hQh
                subst hQh
                exact List.isChain_cons_cons.mpr ⟨hch.1, hQc⟩
            · exact List.nodup_cons.mpr ⟨fun hmem => ha (hQsub a hmem), hQnd⟩
            · cases hQ : Q with
              | nil => simp [hQ] at hQh
              | cons q₀ qt => rw [hQ] at hQl; simpa [List.getLast?_cons_cons] using hQl
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hwQ
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hQsub w hwQ)
lemma q40 {n : ℕ} (G : SimpleGraph (Fin n)) :
    q44 G ↔ 4 ≤ n ∧ ∀ a b : Fin n, ∀ S : Finset (Fin n), ¬ q104 G {a, b} S := by
  constructor
  · rintro ⟨h4, hpath⟩
    refine ⟨h4, fun a b S hsep => ?_⟩
    rcases hsep with ⟨⟨u, huS⟩, hdisj, ⟨v, hvD⟩, hbd⟩
    have hua : u ≠ a := fun h => Finset.disjoint_left.mp hdisj huS (by simp [h])
    have hub : u ≠ b := fun h => Finset.disjoint_left.mp hdisj huS (by simp [h])
    have hvnot := (Finset.mem_sdiff.mp hvD).2
    have hvS : v ∉ S := fun h => hvnot (Finset.mem_union_left _ h)
    have hva : v ≠ a := fun h => hvnot (Finset.mem_union_right _ (by simp [h]))
    have hvb : v ≠ b := fun h => hvnot (Finset.mem_union_right _ (by simp [h]))
    obtain ⟨P, hPch, _, hPh, hPl, haP, hbP⟩ := hpath a b u v hua hub hva hvb
    have havoid : ∀ w ∈ P, w ∉ ({a, b} : Finset (Fin n)) := fun w hw hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact haP hw
      · exact hbP hw
    exact hvS (q130 hbd hPch hPh hPl havoid huS)
  · rintro ⟨h4, hnosep⟩
    refine ⟨h4, fun a b u v hua hub hva hvb => ?_⟩
    let reach : Fin n → Prop := fun w =>
      ∃ P : List (Fin n), P.IsChain G.Adj ∧ P.head? = some u ∧ P.getLast? = some w ∧ a ∉ P ∧ b ∉ P
    let S : Finset (Fin n) := Finset.univ.filter reach
    have huS : u ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, [u], by simp, rfl, rfl, ?_, ?_⟩
      · simp [hua.symm]
      · simp [hub.symm]
    have hdisj : Disjoint S {a, b} := by
      rw [Finset.disjoint_left]
      intro w hwS hwAB
      rcases (Finset.mem_filter.mp hwS).2 with ⟨P, _, _, hPl, haP, hbP⟩
      have hwP : w ∈ P := List.mem_of_getLast? hPl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwAB
      rcases hwAB with rfl | rfl
      · exact haP hwP
      · exact hbP hwP
    have hbd : ∀ x ∈ S, ∀ y : Fin n, G.Adj x y → y ∈ S ∨ y ∈ ({a, b} : Finset (Fin n)) := by
      intro x hxS y hxy
      by_cases hyAB : y ∈ ({a, b} : Finset (Fin n))
      · exact Or.inr hyAB
      · left
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyAB
        rcases (Finset.mem_filter.mp hxS).2 with ⟨P, hPch, hPh, hPl, haP, hbP⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P ++ [y], ?_, ?_, ?_, ?_, ?_⟩
        ·
          have hch_app : ∀ (l : List (Fin n)), l.IsChain G.Adj → l.getLast? = some x → (l ++ [y]).IsChain G.Adj := by
            intro l
            induction l with
            | nil => intro _ h; simp at h
            | cons c t ihl =>
              cases t with
              | nil =>
                intro _ hl; simp at hl; subst hl; simp [hxy]
              | cons d r =>
                intro hc hl
                rw [List.isChain_cons_cons] at hc
                have hl' : (d :: r).getLast? = some x := by simpa [List.getLast?_cons_cons] using hl
                simpa [List.cons_append, List.isChain_cons_cons] using ⟨hc.1, ihl hc.2 hl'⟩
          exact hch_app P hPch hPl
        · cases hP : P with
          | nil => simp [hP] at hPh
          | cons c t => rw [hP] at hPh; simpa using hPh
        · simp
        · simp [haP, Ne.symm hyAB.1]
        · simp [hbP, Ne.symm hyAB.2]
    have hvS : v ∈ S := by
      by_contra hvnot
      have hvD : v ∈ Finset.univ \ (S ∪ {a, b}) := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
        rcases Finset.mem_union.mp hm with hv1 | hv2
        · exact hvnot hv1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          rcases hv2 with rfl | rfl
          · exact hva rfl
          · exact hvb rfl
      exact hnosep a b S ⟨⟨u, huS⟩, hdisj, ⟨v, hvD⟩, hbd⟩
    rcases (Finset.mem_filter.mp hvS).2 with ⟨P, hPch, hPh, hPl, haP, hbP⟩
    obtain ⟨Q, hQc, hQnd, hQh, hQl, hQsub⟩ := q159 P u v hPch hPh hPl
    exact ⟨Q, hQc, hQnd, hQh, hQl, fun ha => haP (hQsub a ha), fun hb => hbP (hQsub b hb)⟩
lemma q35 {n : ℕ} {G : SimpleGraph (Fin n)} (h3 : q44 G) (v : Fin n) :
    3 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card := by
  by_contra hlt
  push Not at hlt
  set N := Finset.univ.filter fun w : Fin n => G.Adj v w
  have hle2 : N.card ≤ 2 := by omega
  have hcov : ∃ a b : Fin n, a ≠ v ∧ b ≠ v ∧
      ∀ w : Fin n, G.Adj v w → w = a ∨ w = b := by
    have h4 := h3.1
    have hex_ne : ∃ d : Fin n, d ≠ v := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) = v
      · exact ⟨⟨1, by omega⟩, fun h => by rw [← h0] at h; exact absurd (congr_arg Fin.val h) (by norm_num)⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hex_ne with ⟨d, hd⟩
    rcases Nat.le_iff_lt_or_eq.mp hle2 with hlt2 | heq2
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with h0 | heq1
      · have hN0 : N.card = 0 := by omega
        refine ⟨d, d, hd, hd, fun w hw => ?_⟩
        have : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        rw [Finset.card_eq_zero.mp hN0] at this; simp at this
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp heq1
        have haN : a ∈ N := by rw [ha]; exact Finset.mem_singleton_self a
        have hav : a ≠ v := (G.ne_of_adj (Finset.mem_filter.mp haN).2).symm
        refine ⟨a, a, hav, hav, fun w hw => ?_⟩
        have : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        rw [ha, Finset.mem_singleton] at this; exact Or.inl this
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp heq2
      have haN : a ∈ N := by rw [hab]; exact Finset.mem_insert_self a {b}
      have hbN : b ∈ N := by rw [hab]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      refine ⟨a, b, (G.ne_of_adj (Finset.mem_filter.mp haN).2).symm,
        (G.ne_of_adj (Finset.mem_filter.mp hbN).2).symm, fun w hw => ?_⟩
      have : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [hab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
  obtain ⟨a, b, hav, hbv, hnbr⟩ := hcov
  have hsep : q104 G {a, b} {v} := by
    refine ⟨Finset.singleton_nonempty v, ?_, ?_, ?_⟩
    · simp [hav.symm, hbv.symm]
    · have h4 := h3.1
      have hcard : ({v, a, b} : Finset (Fin n)).card ≤ 3 := by
        calc ({v, a, b} : Finset (Fin n)).card
            ≤ ({a, b} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; exact Finset.card_le_two
          _ = 3 := rfl
      have hne : (Finset.univ \ ({v} ∪ {a, b}) : Finset (Fin n)).card > 0 := by
        have hsub : ({v} ∪ {a, b} : Finset (Fin n)) = {v, a, b} := by ext x; simp; tauto
        rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      exact Finset.card_pos.mp hne
    · intro u hu w huw
      rw [Finset.mem_singleton] at hu; subst hu
      right
      rcases hnbr w huw with rfl | rfl <;> simp
  exact ((q40 G).mp h3).2 a b {v} hsep
lemma q82 {n : ℕ} {G : SimpleGraph (Fin n)} (h3 : q44 G) :
    G.Connected := by
  have h4 := h3.1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  ·
    have hex_a : ∃ a : Fin n, a ≠ u ∧ a ≠ v := by
      have hcard : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have hpos : 0 < (Finset.univ \ ({u, v} : Finset (Fin n))).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have := (Finset.mem_sdiff.mp ha).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact ⟨a, this.1, this.2⟩
    rcases hex_a with ⟨a, hau, hav⟩
    obtain ⟨P, hPch, _, hPh, hPl, _, _⟩ := h3.2 a a u v hau.symm hau.symm hav.symm hav.symm
    have hreach : ∀ (l : List (Fin n)) (x y : Fin n),
        l.IsChain G.Adj → l.head? = some x → l.getLast? = some y → G.Reachable x y := by
      intro l
      induction l with
      | nil => intro _ _ _ hh; simp at hh
      | cons c t ih =>
        intro x y hc hh hl
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        cases t with
        | nil => simp at hl; subst hl; exact SimpleGraph.Reachable.refl _
        | cons d r =>
          rw [List.isChain_cons_cons] at hc
          have hl' : (d :: r).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl
          exact hc.1.reachable.trans (ih d y hc.2 rfl hl')
    exact hreach P u v hPch hPh hPl
noncomputable def q14 {n : ℕ} {y x : Fin (n + 1)} (h : x ≠ y) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq h)
lemma q5 {n : ℕ} {y x : Fin (n + 1)} (h : x ≠ y) :
    y.succAbove (q14 h) = x :=
  Classical.choose_spec (Fin.exists_succAbove_eq h)
noncomputable def q11 {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    {x y : Fin (n + 1)} (hxy : G.Adj x y) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧
    (G.Adj (y.succAbove a) (y.succAbove b) ∨
     (a = q14 (G.ne_of_adj hxy) ∧ G.Adj y (y.succAbove b)) ∨
     (b = q14 (G.ne_of_adj hxy) ∧ G.Adj (y.succAbove a) y))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h1 | ⟨ha, h2⟩ | ⟨hb, h3⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨ha, h2.symm⟩)
    · exact Or.inr (Or.inl ⟨hb, h3.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
theorem q99 {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (h5 : 5 ≤ n + 1) (h3 : q44 G) :
    ∃ (x y : Fin (n + 1)) (hxy : G.Adj x y), q44 (q11 G hxy) := by
  by_contra hno
  push Not at hno
  have hex_sep : ∀ (x y : Fin (n + 1)), G.Adj x y →
      ∃ (z : Fin (n + 1)) (C : Finset (Fin (n + 1))),
        z ≠ x ∧ z ≠ y ∧ q104 G {x, y, z} C := by
    intro x y hxy
    have hnot3 := hno x y hxy
    rw [q40] at hnot3
    push Not at hnot3
    obtain ⟨a, b, S, hS⟩ := hnot3 (by omega)
    set x' := q14 (G.ne_of_adj hxy)
    have hx' : y.succAbove x' = x := q5 (G.ne_of_adj hxy)
    by_cases hmem : x' = a ∨ x' = b
    ·
      have hab_symm : ∃ c : Fin n, q104 (q11 G hxy) {x', c} S := by
        rcases hmem with rfl | rfl
        · exact ⟨b, hS⟩
        · refine ⟨a, ?_⟩
          have heq : ({a, x'} : Finset (Fin n)) = {x', a} := by ext w; simp [or_comm]
          rwa [heq] at hS
      obtain ⟨c, hSc⟩ := hab_symm
      by_cases hcx : c = x'
      ·
        subst hcx
        exfalso
        let C : Finset (Fin (n + 1)) := S.image y.succAbove
        have hC_sep : q104 G {x, y} C := by
          rcases hSc with ⟨⟨s₀, hs₀⟩, hdisj, ⟨d₀, hd₀⟩, hbd⟩
          refine ⟨⟨y.succAbove s₀, Finset.mem_image_of_mem _ hs₀⟩, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_left]
            intro w hwC hwxy
            rcases Finset.mem_image.mp hwC with ⟨s, hsS, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwxy
            rcases hwxy with h1 | h2
            · have hsx : s = x' := y.succAbove_right_injective (h1.trans hx'.symm)
              exact Finset.disjoint_left.mp hdisj hsS (by simp [hsx])
            · exact y.succAbove_ne s h2
          · refine ⟨y.succAbove d₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
            have hdnot := (Finset.mem_sdiff.mp hd₀).2
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨s, hsS, heq⟩
              exact hdnot (Finset.mem_union_left _ (y.succAbove_right_injective heq ▸ hsS))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h2a | h2b
              · have hdx : d₀ = x' := y.succAbove_right_injective (h2a.trans hx'.symm)
                exact hdnot (Finset.mem_union_right _ (by simp [hdx]))
              · exact y.succAbove_ne d₀ h2b
          · intro u huC v huv
            rcases Finset.mem_image.mp huC with ⟨s, hsS, rfl⟩
            by_cases hvy : v = y
            · exact Or.inr (by simp [hvy])
            · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hvy
              have hst_ne : s ≠ t := fun h => G.loopless.irrefl _ (h ▸ huv)
              have hadj : (q11 G hxy).Adj s t := ⟨hst_ne, Or.inl huv⟩
              rcases hbd s hsS t hadj with htS | htX
              · exact Or.inl (Finset.mem_image_of_mem _ htS)
              · simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at htX
                exact Or.inr (by simp [htX, hx'])
        exact ((q40 G).mp h3).2 x y C hC_sep
      ·
        let z := y.succAbove c
        have hzx : z ≠ x := fun h => hcx (y.succAbove_right_injective (h.trans hx'.symm))
        have hzy : z ≠ y := y.succAbove_ne c
        let C : Finset (Fin (n + 1)) := S.image y.succAbove
        refine ⟨z, C, hzx, hzy, ?_⟩
        rcases hSc with ⟨⟨s₀, hs₀⟩, hdisj, ⟨d₀, hd₀⟩, hbd⟩
        refine ⟨⟨y.succAbove s₀, Finset.mem_image_of_mem _ hs₀⟩, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro w hwC hwA
          rcases Finset.mem_image.mp hwC with ⟨s, hsS, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
          rcases hwA with h1 | h2 | h3'
          · have hsx : s = x' := y.succAbove_right_injective (h1.trans hx'.symm)
            exact Finset.disjoint_left.mp hdisj hsS (by simp [hsx])
          · exact y.succAbove_ne s h2
          · have hsc : s = c := y.succAbove_right_injective h3'
            exact Finset.disjoint_left.mp hdisj hsS (by simp [hsc])
        · refine ⟨y.succAbove d₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
          have hdnot := (Finset.mem_sdiff.mp hd₀).2
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨s, hsS, heq⟩
            exact hdnot (Finset.mem_union_left _ (y.succAbove_right_injective heq ▸ hsS))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2a | h2b | h2c
            · have hdx : d₀ = x' := y.succAbove_right_injective (h2a.trans hx'.symm)
              exact hdnot (Finset.mem_union_right _ (by simp [hdx]))
            · exact y.succAbove_ne d₀ h2b
            · have hdc : d₀ = c := y.succAbove_right_injective h2c
              exact hdnot (Finset.mem_union_right _ (by simp [hdc]))
        · intro u huC v huv
          rcases Finset.mem_image.mp huC with ⟨s, hsS, rfl⟩
          by_cases hvy : v = y
          · exact Or.inr (by simp [hvy])
          · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hvy
            have hst_ne : s ≠ t := fun h => G.loopless.irrefl _ (h ▸ huv)
            have hadj : (q11 G hxy).Adj s t := ⟨hst_ne, Or.inl huv⟩
            rcases hbd s hsS t hadj with htS | htA
            · exact Or.inl (Finset.mem_image_of_mem _ htS)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at htA
              rcases htA with rfl | rfl
              · exact Or.inr (by simp [hx'])
              · exact Or.inr (by simp [z])
    ·
      push Not at hmem
      exfalso
      let C : Finset (Fin (n + 1)) :=
        if x' ∈ S then insert y (S.image y.succAbove) else S.image y.succAbove
      have hC_sep : q104 G {y.succAbove a, y.succAbove b} C := by
        rcases hS with ⟨⟨s₀, hs₀⟩, hdisj, ⟨d₀, hd₀⟩, hbd⟩
        refine ⟨⟨y.succAbove s₀, by dsimp only [C]; split_ifs <;> simp [Finset.mem_image_of_mem _ hs₀]⟩, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro w hwC hwAB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwAB
          have hwy : w ≠ y := by rcases hwAB with rfl | rfl <;> exact y.succAbove_ne _
          have hwimg : w ∈ S.image y.succAbove := by
            dsimp only [C] at hwC; split_ifs at hwC
            · exact (Finset.mem_insert.mp hwC).resolve_left hwy
            · exact hwC
          rcases Finset.mem_image.mp hwimg with ⟨s, hsS, rfl⟩
          rcases hwAB with h1 | h2
          · exact Finset.disjoint_left.mp hdisj hsS (by simp [y.succAbove_right_injective h1])
          · exact Finset.disjoint_left.mp hdisj hsS (by simp [y.succAbove_right_injective h2])
        · refine ⟨y.succAbove d₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
          have hdnot := (Finset.mem_sdiff.mp hd₀).2
          rcases Finset.mem_union.mp hm with h1 | h2
          · have h1img : y.succAbove d₀ ∈ S.image y.succAbove := by
              dsimp only [C] at h1; split_ifs at h1
              · exact (Finset.mem_insert.mp h1).resolve_left (y.succAbove_ne d₀)
              · exact h1
            rcases Finset.mem_image.mp h1img with ⟨s, hsS, heq⟩
            exact hdnot (Finset.mem_union_left _ (y.succAbove_right_injective heq ▸ hsS))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2a | h2b
            · exact hdnot (Finset.mem_union_right _ (by simp [y.succAbove_right_injective h2a]))
            · exact hdnot (Finset.mem_union_right _ (by simp [y.succAbove_right_injective h2b]))
        · intro u huC v huv
          by_cases huy : u = y
          · rw [huy] at huC huv
            have hxS : x' ∈ S := by
              dsimp only [C] at huC; split_ifs at huC with hx'S
              · exact hx'S
              · rcases Finset.mem_image.mp huC with ⟨s, _, hs⟩; exact absurd hs (y.succAbove_ne s)
            have hvy : v ≠ y := (G.ne_of_adj huv).symm
            obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hvy
            by_cases htx : t = x'
            · left; dsimp only [C]; rw [if_pos hxS]
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (htx ▸ hxS))
            · have hadj : (q11 G hxy).Adj x' t := ⟨Ne.symm htx, Or.inr (Or.inl ⟨rfl, huv⟩)⟩
              rcases hbd x' hxS t hadj with htS | htAB
              · left; dsimp only [C]; rw [if_pos hxS]
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ htS)
              · right
                simp only [Finset.mem_insert, Finset.mem_singleton] at htAB ⊢
                rcases htAB with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
          · have huimg : u ∈ S.image y.succAbove := by
              dsimp only [C] at huC; split_ifs at huC
              · exact (Finset.mem_insert.mp huC).resolve_left huy
              · exact huC
            rcases Finset.mem_image.mp huimg with ⟨s, hsS, rfl⟩
            by_cases hvy : v = y
            · subst hvy
              by_cases hsx : s = x'
              · left; dsimp only [C]; rw [if_pos (hsx ▸ hsS)]; exact Finset.mem_insert_self _ _
              · have hadj : (q11 G hxy).Adj s x' := ⟨hsx, Or.inr (Or.inr ⟨rfl, huv⟩)⟩
                rcases hbd s hsS x' hadj with hxS | hxAB
                · left; dsimp only [C]; rw [if_pos hxS]; exact Finset.mem_insert_self _ _
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hxAB
                  exact absurd hxAB (not_or.mpr hmem)
            · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hvy
              have hst : s ≠ t := fun h => G.loopless.irrefl _ (h ▸ huv)
              have hadj : (q11 G hxy).Adj s t := ⟨hst, Or.inl huv⟩
              rcases hbd s hsS t hadj with htS | htAB
              · left; dsimp only [C]; split_ifs <;> simp [Finset.mem_image_of_mem _ htS]
              · right
                simp only [Finset.mem_insert, Finset.mem_singleton] at htAB ⊢
                rcases htAB with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
      exact ((q40 G).mp h3).2 (y.succAbove a) (y.succAbove b) C hC_sep
  have hex_quad : ∃ k : ℕ, ∃ (x y z : Fin (n + 1)) (C : Finset (Fin (n + 1))),
      G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧ q104 G {x, y, z} C ∧ C.card = k := by
    have hdeg := q35 h3 ⟨0, by omega⟩
    have hpos : 0 < (Finset.univ.filter fun w : Fin (n + 1) => G.Adj ⟨0, by omega⟩ w).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have h0y : G.Adj ⟨0, by omega⟩ y := (Finset.mem_filter.mp hy).2
    obtain ⟨z, C, hzx, hzy, hC⟩ := hex_sep ⟨0, by omega⟩ y h0y
    exact ⟨C.card, ⟨0, by omega⟩, y, z, C, h0y, hzx, hzy, hC, rfl⟩
  set kmin := Nat.find hex_quad
  obtain ⟨x, y, z, C, hxy, hzx, hzy, hC, hCcard⟩ := Nat.find_spec hex_quad
  have hex_w : ∃ w ∈ C, G.Adj z w := by
    by_contra hnow; push Not at hnow
    have hC2 : q104 G {x, y} C := by
      refine ⟨hC.1, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro u hu hm; exact Finset.disjoint_left.mp hC.2.1 hu (by simp at hm ⊢; tauto)
      · rcases hC.2.2.1 with ⟨d, hd⟩
        refine ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
        have hdnot := (Finset.mem_sdiff.mp hd).2
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact hdnot (Finset.mem_union_left _ h1)
        · exact hdnot (Finset.mem_union_right _ (by simp at h2 ⊢; tauto))
      · intro u hu v huv
        rcases hC.2.2.2 u hu v huv with hvC | hv3
        · exact Or.inl hvC
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
          rcases hv3 with rfl | rfl | rfl
          · exact Or.inr (by simp)
          · exact Or.inr (by simp)
          · exact absurd huv.symm (hnow u hu)
    exact ((q40 G).mp h3).2 x y C hC2
  obtain ⟨w, hwC, hzw⟩ := hex_w
  obtain ⟨u, C₀, huz, huw, hC₀⟩ := hex_sep z w hzw
  have hchoice : ∃ C' : Finset (Fin (n + 1)), q104 G {z, w, u} C' ∧ x ∉ C' ∧ y ∉ C' := by
    by_cases hx0 : x ∈ C₀
    · refine ⟨Finset.univ \ (C₀ ∪ {z, w, u}), q163 hC₀, ?_, ?_⟩
      · intro hxD; exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_union_left _ hx0)
      · intro hyD
        rcases hC₀.2.2.2 x hx0 y hxy with hyC₀ | hyA
        · exact (Finset.mem_sdiff.mp hyD).2 (Finset.mem_union_left _ hyC₀)
        · exact (Finset.mem_sdiff.mp hyD).2 (Finset.mem_union_right _ hyA)
    · by_cases hy0 : y ∈ C₀
      · refine ⟨Finset.univ \ (C₀ ∪ {z, w, u}), q163 hC₀, ?_, ?_⟩
        · intro hxD
          rcases hC₀.2.2.2 y hy0 x hxy.symm with hxC₀ | hxA
          · exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_union_left _ hxC₀)
          · exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_union_right _ hxA)
        · intro hyD; exact (Finset.mem_sdiff.mp hyD).2 (Finset.mem_union_left _ hy0)
      · exact ⟨C₀, hC₀, hx0, hy0⟩
  obtain ⟨C', hC', hxC', hyC'⟩ := hchoice
  have hex_t : ∃ t ∈ C', G.Adj w t := by
    by_contra hnot; push Not at hnot
    have hC'2 : q104 G {z, u} C' := by
      refine ⟨hC'.1, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro a ha hm; exact Finset.disjoint_left.mp hC'.2.1 ha (by simp at hm ⊢; tauto)
      · rcases hC'.2.2.1 with ⟨d, hd⟩
        refine ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
        have hdnot := (Finset.mem_sdiff.mp hd).2
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact hdnot (Finset.mem_union_left _ h1)
        · exact hdnot (Finset.mem_union_right _ (by simp at h2 ⊢; tauto))
      · intro a ha b hab
        rcases hC'.2.2.2 a ha b hab with hbC' | hb3
        · exact Or.inl hbC'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hb3
          rcases hb3 with rfl | rfl | rfl
          · exact Or.inr (by simp)
          · exact absurd hab.symm (hnot a ha)
          · exact Or.inr (by simp)
    exact ((q40 G).mp h3).2 z u C' hC'2
  obtain ⟨t, htC', hwt⟩ := hex_t
  have htC : t ∈ C := by
    rcases hC.2.2.2 w hwC t hwt with h | h
    · exact h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact absurd htC' hxC'
      · exact absurd htC' hyC'
      · exact absurd htC' (fun hz => Finset.disjoint_left.mp hC'.2.1 hz (by simp))
  have hw_not_C' : w ∉ C' := fun h => Finset.disjoint_left.mp hC'.2.1 h (by simp)
  have hlt_card : (C ∩ C').card < kmin := by
    change (C ∩ C').card < Nat.find hex_quad
    rw [← hCcard]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
    intro heq
    have : w ∈ C ∩ C' := heq.symm ▸ hwC
    exact hw_not_C' (Finset.mem_inter.mp this).2
  have hnew_sep : q104 G {z, w, u} (C ∩ C') := by
    refine ⟨⟨t, Finset.mem_inter.mpr ⟨htC, htC'⟩⟩, ?_, ?_, ?_⟩
    · exact Finset.disjoint_of_subset_left Finset.inter_subset_right hC'.2.1
    ·
      have hxy_ne : x ≠ y := G.ne_of_adj hxy
      have hwx : w ≠ x := fun h => Finset.disjoint_left.mp hC.2.1 hwC (by simp [h])
      have hwy : w ≠ y := fun h => Finset.disjoint_left.mp hC.2.1 hwC (by simp [h])
      by_cases hxu : x = u
      · refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact hyC' (Finset.mem_inter.mp h1).2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h2a | h2b | h2c
          · exact hzy h2a.symm
          · exact hwy h2b.symm
          · exact hxy_ne (hxu.trans h2c.symm)
      · refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact hxC' (Finset.mem_inter.mp h1).2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h2a | h2b | h2c
          · exact hzx h2a.symm
          · exact hwx h2b.symm
          · exact hxu h2c
    · intro p hp q hpq
      obtain ⟨hpC, hpC'⟩ := Finset.mem_inter.mp hp
      rcases hC'.2.2.2 p hpC' q hpq with hqC' | hqA
      · left
        refine Finset.mem_inter.mpr ⟨?_, hqC'⟩
        rcases hC.2.2.2 p hpC q hpq with hqC | hq3
        · exact hqC
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hq3
          rcases hq3 with rfl | rfl | rfl
          · exact absurd hqC' hxC'
          · exact absurd hqC' hyC'
          · exact absurd hqC' (fun hz => Finset.disjoint_left.mp hC'.2.1 hz (by simp))
      · exact Or.inr hqA
  exact Nat.find_min hex_quad hlt_card ⟨z, w, u, C ∩ C', hzw, huz, huw, hnew_sep, rfl⟩
private lemma q59 {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (b + m - a) % m = if a ≤ b then b - a else b + m - a := by
  split_ifs with h
  · have heq : b + m - a = (b - a) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)
private lemma q91 {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : a + b = (a + b - m) + m := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private lemma q172 {m a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    0 < (b + m - a) % m := by
  rw [q59 ha hb]; split_ifs <;> omega
private lemma q48 {m r j : ℕ} (hm : 0 < m) (hj : j < m) :
    ((r + j) % m + m - (r + 0) % m) % m = j := by
  have hr : r % m < m := Nat.mod_lt _ hm
  have h1 : (r + j) % m = (r % m + j) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
  rw [add_zero, h1, q91 hr hj]
  split_ifs with h
  · rw [q59 hr h]; split_ifs <;> omega
  · rw [q59 hr (by omega)]; split_ifs <;> omega
private lemma q142 {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (b + m - a) % m) % m = b := by
  rw [q59 ha hb]
  split_ifs with h
  · have : a + (b - a) = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]
  · have : a + (b + m - a) = b + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
private lemma q56 {m a t₁ t₂ : ℕ} (ha : a < m) (ht₁ : t₁ < m) (ht₂ : t₂ < m)
    (heq : (a + t₁) % m = (a + t₂) % m) : t₁ = t₂ := by
  rw [q91 ha ht₁, q91 ha ht₂] at heq
  split_ifs at heq <;> omega
private lemma q186 {m p q t : ℕ} (hp : p < m) (hq : q < m) (ht : t < m) :
    ((q + t) % m + m - p) % m = ((q + m - p) % m + t) % m := by
  rw [q91 hq ht, q59 hp hq]
  split_ifs with h1 h2
  · rw [q59 hp h1, q91 (by omega) ht]; split_ifs <;> omega
  · rw [q59 hp h1, q91 (by omega) ht]; split_ifs <;> omega
  · rw [q59 hp (by omega), q91 (by omega) ht]; split_ifs <;> omega
  · rw [q59 hp (by omega), q91 (by omega) ht]; split_ifs <;> omega
private lemma q184 {m p q r : ℕ} (hp : p < m) (hq : q < m) (hr : r < m)
    (hle : (q + m - p) % m ≤ (r + m - p) % m) :
    (r + m - q) % m = (r + m - p) % m - (q + m - p) % m := by
  rw [q59 hp hq, q59 hp hr] at hle ⊢
  rw [q59 hq hr]
  split_ifs at hle ⊢ <;> omega
private lemma q182 {m p r : ℕ} (hp : p < m) (hr : r < m) (hne : p ≠ r) :
    (p + m - r) % m = m - (r + m - p) % m := by
  rw [q59 hr hp, q59 hp hr]; split_ifs <;> omega
def q4 {α : Type*} : List α → List (α × α)
  | [] => []
  | [a] => [(a, a)]
  | a :: b :: t => (a :: b :: t).zip ((b :: t) ++ [a])
def q60 {n : ℕ} (G : SimpleGraph (Fin n)) (C : List (Fin n)) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ ∀ p ∈ q4 C, G.Adj p.1 p.2
def q183 {m : ℕ} (a b c d : Fin m) : Prop :=
  0 < (b.val + m - a.val) % m ∧
  (b.val + m - a.val) % m < (c.val + m - a.val) % m ∧
  (c.val + m - a.val) % m < (d.val + m - a.val) % m
def q15 {m : ℕ} (hm : 0 < m) (r : ℕ) (i : Fin m) : Fin m :=
  ⟨(r + i.val) % m, Nat.mod_lt _ hm⟩
theorem q116 {m : ℕ} (hm : 3 ≤ m)
    (inX inY : Fin m → Prop)
    (hcov : ∀ i : Fin m, inX i ∨ inY i)
    (hX2 : 2 ≤ (Finset.univ.filter inX).card)
    (hY2 : 2 ≤ (Finset.univ.filter inY).card) :
    (∃ a b c : Fin m, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ inX a ∧ inY a ∧ inX b ∧ inY b ∧ inX c ∧ inY c) ∨
    (∃ a b c d : Fin m, q183 a b c d ∧ inX a ∧ inY b ∧ inX c ∧ inY d) ∨
    (∃ (r : ℕ) (a : Fin m), 1 ≤ a.val ∧
      (∀ i : Fin m, inX (q15 (by omega) r i) ↔ i.val ≤ a.val) ∧
      (∀ i : Fin m, inY (q15 (by omega) r i) ↔
        a.val < i.val ∨ (i = a ∧ inY (q15 (by omega) r a)) ∨
        (i.val = 0 ∧ inY (q15 (by omega) r ⟨0, by omega⟩)))) := by
  have hm_pos : 0 < m := by omega
  by_cases hXall : ∀ i : Fin m, inX i
  ·
    by_cases hY3 : 3 ≤ (Finset.univ.filter inY).card
    · left
      obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :
          ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            a ∈ Finset.univ.filter inY ∧ b ∈ Finset.univ.filter inY ∧ c ∈ Finset.univ.filter inY := by
        obtain ⟨s, hs_sub, hs3⟩ := Finset.exists_subset_card_eq hY3
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs3
        exact ⟨a, b, c, hab, hac, hbc, hs_sub (by simp), hs_sub (by simp), hs_sub (by simp)⟩
      exact ⟨a, b, c, hab, hbc, hac, hXall a, (Finset.mem_filter.mp ha).2,
        hXall b, (Finset.mem_filter.mp hb).2, hXall c, (Finset.mem_filter.mp hc).2⟩
    · have hYeq2 : (Finset.univ.filter inY).card = 2 := by omega
      obtain ⟨p, q, hpq, hY_eq⟩ := Finset.card_eq_two.mp hYeq2
      have hpY : inY p := (Finset.mem_filter.mp (hY_eq ▸ Finset.mem_insert_self p {q})).2
      have hqY : inY q := (Finset.mem_filter.mp (hY_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
      let dpq := (q.val + m - p.val) % m
      have hdpq_pos : 0 < dpq := q172 p.isLt q.isLt (fun h => hpq (Fin.ext h))
      have hdpq_lt : dpq < m := Nat.mod_lt _ hm_pos
      by_cases hadj1 : dpq = 1
      ·
        right; right
        refine ⟨q.val, ⟨m - 1, by omega⟩, by simp; omega, fun i => by simp [hXall, show i.val ≤ m - 1 by omega], fun i => ?_⟩
        have hmemY : ∀ z : Fin m, inY z ↔ z = p ∨ z = q := fun z => by
          have := Finset.ext_iff.mp hY_eq z
          simpa using this
        have h0_eq : q15 hm_pos q.val ⟨0, hm_pos⟩ = q := by
          ext; simp [q15, Nat.mod_eq_of_lt q.isLt]
        have hm1_eq : q15 hm_pos q.val ⟨m - 1, by omega⟩ = p := by
          ext; simp only [q15]
          rw [q91 q.isLt (by omega)]
          have hd : (q.val + m - p.val) % m = 1 := hadj1
          rw [q59 p.isLt q.isLt] at hd
          split_ifs at hd ⊢ <;> omega
        rw [h0_eq, hm1_eq, hmemY]
        have hlt_false : ¬ (m - 1 < i.val) := by omega
        simp only [hlt_false, false_or, hpY, hqY, and_true]
        constructor
        · rintro (h | h)
          · left
            have hi := congr_arg Fin.val h; simp only [q15] at hi
            have hm1v := congr_arg Fin.val hm1_eq; simp only [q15] at hm1v
            exact Fin.ext (q56 q.isLt i.isLt (by omega) (hi.trans hm1v.symm))
          · right
            have hi := congr_arg Fin.val h; simp only [q15] at hi
            have h0v := congr_arg Fin.val h0_eq; simp only [q15] at h0v
            exact q56 q.isLt i.isLt hm_pos (hi.trans h0v.symm)
        · rintro (hi | hi)
          · left; rw [hi, hm1_eq]
          · right; exact (by have : i = ⟨0, hm_pos⟩ := Fin.ext hi; rw [this, h0_eq])
      · by_cases hadj2 : dpq = m - 1
        ·
          right; right
          refine ⟨p.val, ⟨m - 1, by omega⟩, by simp; omega, fun i => by simp [hXall, show i.val ≤ m - 1 by omega], fun i => ?_⟩
          have hmemY : ∀ z : Fin m, inY z ↔ z = p ∨ z = q := fun z => by
            have := Finset.ext_iff.mp hY_eq z
            simpa using this
          have h0_eq : q15 hm_pos p.val ⟨0, hm_pos⟩ = p := by
            ext; simp [q15, Nat.mod_eq_of_lt p.isLt]
          have hm1_eq : q15 hm_pos p.val ⟨m - 1, by omega⟩ = q := by
            ext; simp only [q15]
            rw [q91 p.isLt (by omega)]
            have hd : (q.val + m - p.val) % m = m - 1 := hadj2
            rw [q59 p.isLt q.isLt] at hd
            split_ifs at hd ⊢ <;> omega
          rw [h0_eq, hm1_eq, hmemY]
          have hlt_false : ¬ (m - 1 < i.val) := by omega
          simp only [hlt_false, false_or, hpY, hqY, and_true]
          constructor
          · rintro (h | h)
            · right
              have hi := congr_arg Fin.val h; simp only [q15] at hi
              have h0v := congr_arg Fin.val h0_eq; simp only [q15] at h0v
              exact q56 p.isLt i.isLt hm_pos (hi.trans h0v.symm)
            · left
              have hi := congr_arg Fin.val h; simp only [q15] at hi
              have hm1v := congr_arg Fin.val hm1_eq; simp only [q15] at hm1v
              exact Fin.ext (q56 p.isLt i.isLt (by omega) (hi.trans hm1v.symm))
          · rintro (hi | hi)
            · right; rw [hi, hm1_eq]
            · left; exact (by have : i = ⟨0, hm_pos⟩ := Fin.ext hi; rw [this, h0_eq])
        ·
          right; left
          let u₁ : Fin m := ⟨(p.val + 1) % m, Nat.mod_lt _ hm_pos⟩
          let u₂ : Fin m := ⟨(q.val + 1) % m, Nat.mod_lt _ hm_pos⟩
          refine ⟨u₁, q, u₂, p, ?_, hXall u₁, hqY, hXall u₂, hpY⟩
          unfold q183
          have h1 : (q.val + m - u₁.val) % m = dpq - 1 := by
            have hle : (u₁.val + m - p.val) % m ≤ (q.val + m - p.val) % m := by
              have hu1 : (u₁.val + m - p.val) % m = 1 := by
                dsimp only [u₁]
                have := q48 hm_pos (show 1 < m by omega) (r := p.val)
                simpa [Nat.mod_eq_of_lt p.isLt] using this
              rw [hu1]; change 1 ≤ dpq; omega
            rw [q184 p.isLt u₁.isLt q.isLt hle]
            have hu1 : (u₁.val + m - p.val) % m = 1 := by
              dsimp only [u₁]
              have := q48 hm_pos (show 1 < m by omega) (r := p.val)
              simpa [Nat.mod_eq_of_lt p.isLt] using this
            rw [hu1]
          have h2 : (u₂.val + m - u₁.val) % m = dpq := by
            dsimp only [u₂]
            rw [q186 u₁.isLt q.isLt (by omega), h1, Nat.mod_eq_of_lt (by omega)]
            omega
          have h3 : (p.val + m - u₁.val) % m = m - 1 := by
            have hu1 : (u₁.val + m - p.val) % m = 1 := by
              dsimp only [u₁]
              have := q48 hm_pos (show 1 < m by omega) (r := p.val)
              simpa [Nat.mod_eq_of_lt p.isLt] using this
            have hne : p.val ≠ u₁.val := by
              intro h; rw [← h, q59 p.isLt p.isLt] at hu1; simp at hu1
            rw [q182 p.isLt u₁.isLt hne, hu1]
          rw [h1, h2, h3]; omega
  ·
    push Not at hXall
    obtain ⟨s₀, hs₀⟩ := hXall
    have hex_X : ∃ t₀ : Fin m, inX t₀ := by
      have hpos : 0 < (Finset.univ.filter inX).card := by omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      exact ⟨t, (Finset.mem_filter.mp ht).2⟩
    obtain ⟨t₀, ht₀⟩ := hex_X
    have hex_k : ∃ k : ℕ, inX (q15 hm_pos s₀.val ⟨k % m, Nat.mod_lt _ hm_pos⟩) := by
      refine ⟨(t₀.val + m - s₀.val) % m, ?_⟩
      have heq : q15 hm_pos s₀.val ⟨((t₀.val + m - s₀.val) % m) % m, Nat.mod_lt _ hm_pos⟩ = t₀ := by
        ext; simp only [q15, Nat.mod_mod]
        exact q142 s₀.isLt t₀.isLt
      rwa [heq]
    let k := Nat.find hex_k
    have hk_in : inX (q15 hm_pos s₀.val ⟨k % m, Nat.mod_lt _ hm_pos⟩) := Nat.find_spec hex_k
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_in
      have heq : q15 hm_pos s₀.val ⟨0 % m, Nat.mod_lt _ hm_pos⟩ = s₀ := by
        ext; simp [q15, Nat.mod_eq_of_lt s₀.isLt]
      rw [heq] at hk_in
      exact hs₀ hk_in
    have hk_prev : ¬ inX (q15 hm_pos s₀.val ⟨(k - 1) % m, Nat.mod_lt _ hm_pos⟩) :=
      Nat.find_min hex_k (by omega)
    let r : ℕ := (s₀.val + k) % m
    have hr_lt : r < m := Nat.mod_lt _ hm_pos
    have hr0 : inX (q15 hm_pos r ⟨0, hm_pos⟩) := by
      have heq : q15 hm_pos r ⟨0, hm_pos⟩ = q15 hm_pos s₀.val ⟨k % m, Nat.mod_lt _ hm_pos⟩ := by
        ext; simp only [q15, r, add_zero, Nat.mod_mod, Nat.add_mod_mod]
      rwa [heq]
    have hrm1 : ¬ inX (q15 hm_pos r ⟨m - 1, by omega⟩) := by
      have heq : q15 hm_pos r ⟨m - 1, by omega⟩ = q15 hm_pos s₀.val ⟨(k - 1) % m, Nat.mod_lt _ hm_pos⟩ := by
        ext; simp only [q15, r, Nat.mod_add_mod, Nat.add_mod_mod]
        have h1 : s₀.val + k + (m - 1) = (s₀.val + (k - 1)) + m := by omega
        rw [h1, Nat.add_mod_right]
      rwa [heq]
    have hrm1_Y : inY (q15 hm_pos r ⟨m - 1, by omega⟩) := (hcov _).resolve_left hrm1
    let SX : Finset (Fin m) := Finset.univ.filter fun i => inX (q15 hm_pos r i)
    have hSX_card : SX.card = (Finset.univ.filter inX).card := by
      refine Finset.card_nbij (q15 hm_pos r) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h
        have hv := congr_arg Fin.val h; simp only [q15] at hv
        exact Fin.ext (q56 hr_lt i₁.isLt i₂.isLt hv)
      · intro j hj
        refine ⟨⟨(j.val + m - r) % m, Nat.mod_lt _ hm_pos⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq : q15 hm_pos r ⟨(j.val + m - r) % m, Nat.mod_lt _ hm_pos⟩ = j := by
            ext; simp only [q15]; exact q142 hr_lt j.isLt
          rw [heq]; exact (Finset.mem_filter.mp hj).2
        · ext; simp only [q15]; exact q142 hr_lt j.isLt
    have hSX_ne : SX.Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩⟩
    let aFin : Fin m := SX.max' hSX_ne
    let a : ℕ := aFin.val
    have ha_inX : inX (q15 hm_pos r aFin) := (Finset.mem_filter.mp (Finset.max'_mem SX hSX_ne)).2
    have ha_lt : a < m - 1 := by
      have hne : aFin ≠ ⟨m - 1, by omega⟩ := fun h => hrm1 (h ▸ ha_inX)
      have := aFin.isLt
      have : aFin.val ≠ m - 1 := fun hv => hne (Fin.ext hv)
      omega
    have ha_ge1 : 1 ≤ a := by
      by_contra h0
      have ha0 : aFin = ⟨0, hm_pos⟩ := Fin.ext (show aFin.val = 0 by change ¬ 1 ≤ aFin.val at h0; omega)
      have hsub : SX ⊆ {⟨0, hm_pos⟩} := fun i hi => by
        rw [Finset.mem_singleton]
        have hle := Finset.le_max' SX i hi
        exact Fin.ext (by change i.val ≤ aFin.val at hle; rw [ha0] at hle; exact Nat.le_zero.mp hle)
      have hle1 : SX.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    by_cases hgap : ∃ j : Fin m, j.val < a ∧ ¬ inX (q15 hm_pos r j)
    ·
      obtain ⟨j, hja, hjnot⟩ := hgap
      have hjpos : 0 < j.val := by
        by_contra h0; exact hjnot (by have : j = ⟨0, hm_pos⟩ := Fin.ext (show j.val = 0 by omega); rwa [this])
      have hjY : inY (q15 hm_pos r j) := (hcov _).resolve_left hjnot
      right; left
      refine ⟨q15 hm_pos r ⟨0, hm_pos⟩, q15 hm_pos r j, q15 hm_pos r aFin,
        q15 hm_pos r ⟨m - 1, by omega⟩, ?_, hr0, hjY, ha_inX, hrm1_Y⟩
      unfold q183
      simp only [q15]
      rw [q48 hm_pos j.isLt, q48 hm_pos aFin.isLt,
        q48 hm_pos (by omega)]
      exact ⟨hjpos, hja, ha_lt⟩
    · push Not at hgap
      have hX_iff : ∀ i : Fin m, inX (q15 hm_pos r i) ↔ i.val ≤ a := by
        intro i; constructor
        · intro hi
          have := Finset.le_max' SX i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          exact this
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact (Fin.ext heq : i = aFin) ▸ ha_inX
          · exact hgap i hlt
      by_cases hintY : ∃ j : Fin m, 0 < j.val ∧ j.val < a ∧ inY (q15 hm_pos r j)
      · obtain ⟨j, hjpos, hja, hjY⟩ := hintY
        right; left
        refine ⟨q15 hm_pos r ⟨0, hm_pos⟩, q15 hm_pos r j, q15 hm_pos r aFin,
          q15 hm_pos r ⟨m - 1, by omega⟩, ?_, hr0, hjY, ha_inX, hrm1_Y⟩
        unfold q183
        simp only [q15]
        rw [q48 hm_pos j.isLt, q48 hm_pos aFin.isLt,
          q48 hm_pos (by omega)]
        exact ⟨hjpos, hja, ha_lt⟩
      · push Not at hintY
        right; right
        refine ⟨r, aFin, ha_ge1, hX_iff, fun i => ?_⟩
        constructor
        · intro hiY
          by_cases hgt : aFin.val < i.val
          · exact Or.inl hgt
          · by_cases heqa : i = aFin
            · exact Or.inr (Or.inl ⟨heqa, by rwa [← heqa]⟩)
            · by_cases heq0 : i.val = 0
              · exact Or.inr (Or.inr ⟨heq0, by have : (⟨0, hm_pos⟩ : Fin m) = i := Fin.ext heq0.symm; rwa [this]⟩)
              · have hne_val : i.val ≠ aFin.val := fun h => heqa (Fin.ext h)
                exact absurd hiY (hintY i (by omega) (by change i.val < aFin.val; omega))
        · rintro (hgt | ⟨heqa, hYa⟩ | ⟨heq0, hY0⟩)
          · exact (hcov _).resolve_left (fun hX => by have := (hX_iff i).mp hX; change i.val ≤ aFin.val at this; omega)
          · rwa [heqa]
          · have : i = ⟨0, hm_pos⟩ := Fin.ext heq0; rwa [this]
lemma q7 {α : Type*} {C : List α} (hm : 2 ≤ C.length) (u w : α) :
    (u, w) ∈ q4 C ↔
      ∃ k : Fin C.length, C.get k = u ∧
        C.get ⟨(k.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = w := by
  cases C with
  | nil => simp at hm
  | cons a t =>
    cases t with
    | nil => simp at hm
    | cons b r =>
      have hlen_zip : ((a :: b :: r).zip ((b :: r) ++ [a])).length = (a :: b :: r).length := by simp
      simp only [q4, List.mem_iff_getElem, hlen_zip]
      constructor
      · rintro ⟨idx, hidx, hget⟩
        simp only [List.getElem_zip, Prod.mk.injEq] at hget
        refine ⟨⟨idx, hidx⟩, hget.1, ?_⟩
        rw [List.get_eq_getElem]
        by_cases hlast : idx = (b :: r).length
        · have h1 : (idx + 1) % (a :: b :: r).length = 0 := by
            rw [List.length_cons, hlast, Nat.mod_self]
          simp only [h1, List.getElem_cons_zero]
          simpa [hlast] using hget.2
        · have hlt : idx < (b :: r).length := by
            have : (a :: b :: r).length = (b :: r).length + 1 := rfl; omega
          have h1 : (idx + 1) % (a :: b :: r).length = idx + 1 :=
            Nat.mod_eq_of_lt (by have : (a :: b :: r).length = (b :: r).length + 1 := rfl; omega)
          simp only [h1, List.getElem_cons_succ]
          rw [List.getElem_append_left hlt] at hget
          exact hget.2
      · rintro ⟨⟨idx, hidx⟩, h1, h2⟩
        refine ⟨idx, hidx, ?_⟩
        simp only [List.getElem_zip, Prod.mk.injEq]
        refine ⟨h1, ?_⟩
        rw [List.get_eq_getElem] at h2
        by_cases hlast : idx = (b :: r).length
        · have h1' : (idx + 1) % (a :: b :: r).length = 0 := by
            rw [List.length_cons, hlast, Nat.mod_self]
          simp only [h1', List.getElem_cons_zero] at h2
          simpa [hlast] using h2
        · have hlt : idx < (b :: r).length := by
            have : (a :: b :: r).length = (b :: r).length + 1 := rfl; omega
          have h1' : (idx + 1) % (a :: b :: r).length = idx + 1 :=
            Nat.mod_eq_of_lt (by have : (a :: b :: r).length = (b :: r).length + 1 := rfl; omega)
          simp only [h1', List.getElem_cons_succ] at h2
          rw [List.getElem_append_left hlt]
          exact h2
def q171 {n : ℕ} (G : SimpleGraph (Fin n)) (e₀ : Edge G) : Prop :=
  ∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2),
    (∀ i, IsFlow (b i)) ∧
    (∀ x : Edge G → ZMod 2, IsFlow x →
      ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧
    (∀ e, Nat.card {i : Fin k // b i e ≠ 0} ≤ 2) ∧
    Nat.card {i : Fin k // b i e₀ ≠ 0} ≤ 1
noncomputable def q31 {n : ℕ} (G : SimpleGraph (Fin n)) (C : List (Fin n)) : Edge G → ZMod 2 :=
  fun e => if (e.val.1, e.val.2) ∈ q4 C ∨ (e.val.2, e.val.1) ∈ q4 C then 1 else 0
lemma q177 {n : ℕ} {G : SimpleGraph (Fin n)} {C : List (Fin n)} (hC : q60 G C) :
    IsFlow (q31 G C) := by
  have hm : 3 ≤ C.length := hC.1
  have hm2 : 2 ≤ C.length := by omega
  have hnd : C.Nodup := hC.2.1
  intro v
  by_cases hv : v ∈ C
  ·
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
    have hm_pos : 0 < C.length := by omega
    let prev : Fin n := C.get ⟨(i.val + C.length - 1) % C.length, Nat.mod_lt _ hm_pos⟩
    let next : Fin n := C.get ⟨(i.val + 1) % C.length, Nat.mod_lt _ hm_pos⟩
    have hCinj := List.nodup_iff_injective_get.mp hnd
    have hpn : prev ≠ next := fun h => by
      have hv := congr_arg Fin.val (hCinj h); dsimp only at hv
      have h1 : (i.val + C.length - 1) % C.length = (i.val + (C.length - 1)) % C.length := by congr 1; omega
      rw [h1] at hv
      have := q56 i.isLt (by omega) (by omega) hv; omega
    have hvp : v ≠ prev := fun h => by
      have hv := congr_arg Fin.val (hCinj (hi.trans h)); dsimp only at hv
      have h1 : (i.val + C.length - 1) % C.length = (i.val + (C.length - 1)) % C.length := by congr 1; omega
      have h2 : (i.val + 0) % C.length = i.val := by simp [Nat.mod_eq_of_lt i.isLt]
      have hv' : (i.val + 0) % C.length = (i.val + (C.length - 1)) % C.length := h2.trans (hv.trans h1)
      have := q56 i.isLt (by omega) (by omega) hv'; omega
    have hvn : v ≠ next := fun h => by
      have hv := congr_arg Fin.val (hCinj (hi.trans h)); dsimp only at hv
      have h2 : (i.val + 0) % C.length = i.val := by simp [Nat.mod_eq_of_lt i.isLt]
      have hv' : (i.val + 0) % C.length = (i.val + 1) % C.length := h2.trans hv
      have := q56 i.isLt (by omega) (by omega) hv'; omega
    have hprev_cyc : (prev, v) ∈ q4 C := (q7 hm2 prev v).mpr
      ⟨⟨(i.val + C.length - 1) % C.length, Nat.mod_lt _ hm_pos⟩, rfl, by
        rw [← hi]; congr 1; ext; dsimp only
        rw [Nat.mod_add_mod, show i.val + C.length - 1 + 1 = i.val + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]⟩
    have hnext_cyc : (v, next) ∈ q4 C := (q7 hm2 v next).mpr ⟨i, hi, rfl⟩
    have hadj_p : G.Adj prev v := hC.2.2 _ hprev_cyc
    have hadj_n : G.Adj v next := hC.2.2 _ hnext_cyc
    let ep : Edge G := q47 hadj_p
    let en : Edge G := q47 hadj_n
    have hepn : ep ≠ en := by
      intro heq
      have hv_eq := congr_arg Subtype.val heq
      unfold ep en q47 at hv_eq
      split_ifs at hv_eq <;> simp only [Prod.mk.injEq] at hv_eq
      · exact hvn hv_eq.2
      · exact hpn hv_eq.1
      · exact hpn hv_eq.2
      · exact hvn hv_eq.1
    have hinc_pair : ∀ e : Edge G,
        (if v = e.val.1 ∨ v = e.val.2 then q31 G C e else 0) =
        if e = ep ∨ e = en then 1 else 0 := by
      intro e
      by_cases he : e = ep ∨ e = en
      · rw [if_pos he]
        rcases he with rfl | rfl
        · have hvinc : v = ep.val.1 ∨ v = ep.val.2 := by unfold ep q47; split_ifs <;> simp
          have hcf : q31 G C ep = 1 := by
            unfold q31; rw [if_pos]; unfold ep q47; split_ifs <;> simp [hprev_cyc]
          rw [if_pos hvinc, hcf]
        · have hvinc : v = en.val.1 ∨ v = en.val.2 := by unfold en q47; split_ifs <;> simp
          have hcf : q31 G C en = 1 := by
            unfold q31; rw [if_pos]; unfold en q47; split_ifs <;> simp [hnext_cyc]
          rw [if_pos hvinc, hcf]
      · rw [if_neg he]
        by_cases hvinc : v = e.val.1 ∨ v = e.val.2
        · rw [if_pos hvinc]
          unfold q31
          rw [if_neg]
          intro hmem
          have hex : ∃ w, (v = e.val.1 ∧ w = e.val.2 ∨ v = e.val.2 ∧ w = e.val.1) ∧
              ((v, w) ∈ q4 C ∨ (w, v) ∈ q4 C) := by
            rcases hvinc with h1 | h2
            · exact ⟨e.val.2, Or.inl ⟨h1, rfl⟩, by rwa [← h1] at hmem⟩
            · exact ⟨e.val.1, Or.inr ⟨h2, rfl⟩, by rw [← h2] at hmem; exact hmem.symm⟩
          obtain ⟨w, hw_end, hw_cyc⟩ := hex
          have hw_pn : w = next ∨ w = prev := by
            rcases hw_cyc with h1 | h2
            · rcases (q7 hm2 v w).mp h1 with ⟨k, hk1, hk2⟩
              have hki : k = i := hCinj (hk1.trans hi.symm)
              subst hki; exact Or.inl hk2.symm
            · rcases (q7 hm2 w v).mp h2 with ⟨k, hk1, hk2⟩
              have hki : (k.val + 1) % C.length = i.val := congr_arg Fin.val (hCinj (hk2.trans hi.symm))
              have hkp : k = ⟨(i.val + C.length - 1) % C.length, Nat.mod_lt _ hm_pos⟩ := Fin.ext (by
                dsimp only
                rw [q91 k.isLt (by omega)] at hki
                rw [q59 (by omega) i.isLt]
                split_ifs at hki ⊢ <;> omega)
              rw [hkp] at hk1; exact Or.inr hk1.symm
          apply he
          rcases hw_pn with rfl | rfl
          · right
            apply Subtype.ext; unfold en q47
            rcases hw_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hlt : v < next := h1 ▸ h2 ▸ e.2.1
              simp only [hlt, ↓reduceDIte]; exact Prod.ext h1.symm h2.symm
            · have hgt : ¬ v < next := not_lt_of_gt (h1 ▸ h2 ▸ e.2.1)
              simp only [hgt, ↓reduceDIte]; exact Prod.ext h2.symm h1.symm
          · left
            apply Subtype.ext; unfold ep q47
            rcases hw_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hgt : ¬ prev < v := not_lt_of_gt (h1 ▸ h2 ▸ e.2.1)
              simp only [hgt, ↓reduceDIte]; exact Prod.ext h1.symm h2.symm
            · have hlt : prev < v := h1 ▸ h2 ▸ e.2.1
              simp only [hlt, ↓reduceDIte]; exact Prod.ext h2.symm h1.symm
        · rw [if_neg hvinc]
    simp_rw [hinc_pair]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ep),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hepn.symm, Finset.mem_univ _⟩)]
    have hrest : ∑ e ∈ (Finset.univ.erase ep).erase en, (if e = ep ∨ e = en then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have h1 := (Finset.mem_erase.mp he).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      simp [h1, h2]
    rw [hrest, add_zero]
    simp only [true_or, or_true, ↓reduceIte]
    rfl
  ·
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hvinc : v = e.val.1 ∨ v = e.val.2
    · rw [if_pos hvinc]; unfold q31; rw [if_neg]
      intro hmem
      have hmemC : ∀ p ∈ q4 C, p.1 ∈ C ∧ p.2 ∈ C := by
        rintro ⟨p1, p2⟩ hp
        obtain ⟨k, rfl, rfl⟩ := (q7 hm2 p1 p2).mp hp
        exact ⟨List.get_mem C _, List.get_mem C _⟩
      rcases hmem with h1 | h2
      · rcases hvinc with rfl | rfl
        · exact hv (hmemC _ h1).1
        · exact hv (hmemC _ h1).2
      · rcases hvinc with rfl | rfl
        · exact hv (hmemC _ h2).2
        · exact hv (hmemC _ h2).1
    · rw [if_neg hvinc]
def q88 {n : ℕ} (G : SimpleGraph (Fin n)) (F : List (List (Fin n))) (i j : Fin F.length) : Prop :=
  ∃ e : Edge G, q31 G (F.get i) e ≠ 0 ∧ q31 G (F.get j) e ≠ 0
def q117 {n : ℕ} (G : SimpleGraph (Fin n)) (F : List (List (Fin n))) : Prop :=
  ∀ i j : Fin F.length, Relation.ReflTransGen (q88 G F) i j
theorem q125 {n : ℕ} {G : SimpleGraph (Fin n)}
    (F : List (List (Fin n)))
    (hF_cyc : ∀ C ∈ F, q60 G C)
    (hF_len : F.length = Module.finrank (ZMod 2) (q58 G) + 1)
    (hF_exact2 : ∀ e : Edge G, (Finset.univ.filter fun i : Fin F.length => q31 G (F.get i) e ≠ 0).card = 2)
    (hF_dual : q117 G F)
    (e₀ : Edge G) :
    q171 G e₀ := by
  have he₀_card := hF_exact2 e₀
  obtain ⟨i₀, i₁, hi₀₁, hS_e0⟩ := Finset.card_eq_two.mp he₀_card
  have hi₀_in : i₀ ∈ Finset.univ.filter (fun i : Fin F.length => q31 G (F.get i) e₀ ≠ 0) := by
    rw [hS_e0]; simp
  have hi₀_mem : q31 G (F.get i₀) e₀ ≠ 0 := (Finset.mem_filter.mp hi₀_in).2
  set k := Module.finrank (ZMod 2) (q58 G)
  have hcard_other : Fintype.card {i : Fin F.length // i ≠ i₀} = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, hF_len]
    omega
  let idxEquiv : Fin k ≃ {i : Fin F.length // i ≠ i₀} := (Fintype.equivFinOfCardEq hcard_other).symm
  let b : Fin k → Edge G → ZMod 2 := fun j => q31 G (F.get (idxEquiv j).val)
  have hb_flow : ∀ j, IsFlow (b j) := fun j => q177 (hF_cyc _ (List.get_mem F _))
  let L : (Fin k → ZMod 2) →ₗ[ZMod 2] q58 G :=
    { toFun := fun c => ⟨fun e => ∑ j, c j * b j e, by
        have hmem : (∑ j : Fin k, c j • b j) ∈ q58 G :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (q144.mpr (hb_flow j))
        convert hmem using 1
        ext e; simp [Finset.sum_apply, smul_eq_mul]⟩
      map_add' := fun c₁ c₂ => by ext e; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext e; simp [mul_assoc, Finset.mul_sum] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let cFull : Fin F.length → ZMod 2 := fun i => if h : i = i₀ then 0 else c (idxEquiv.symm ⟨i, h⟩)
    have hsum0 : ∀ e : Edge G, ∑ i : Fin F.length, cFull i * q31 G (F.get i) e = 0 := by
      intro e
      have hce : (∑ j : Fin k, c j * b j e) = 0 := by
        have := congr_arg (fun z : q58 G => z.val e) hc
        simpa [L] using this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [cFull, ↓reduceDIte, zero_mul, zero_add]
      rw [← hce]
      symm
      refine Finset.sum_nbij (fun j => (idxEquiv j).val)
        (fun j _ => Finset.mem_erase.mpr ⟨(idxEquiv j).2, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => idxEquiv.injective (Subtype.ext h))
        (fun i hi => ⟨idxEquiv.symm ⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, by simp⟩)
        (fun j _ => ?_)
      simp only [b, dif_neg (idxEquiv j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    have hstep_eq : ∀ i j : Fin F.length, q88 G F i j → cFull i = cFull j := by
      rintro i j ⟨e, hi, hj⟩
      by_cases hij : i = j
      · rw [hij]
      · obtain ⟨p, q, hpq, hSpq⟩ := Finset.card_eq_two.mp (hF_exact2 e)
        have hiS : i ∈ ({p, q} : Finset (Fin F.length)) := by
          rw [← hSpq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hjS : j ∈ ({p, q} : Finset (Fin F.length)) := by
          rw [← hSpq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have hSij : Finset.univ.filter (fun r : Fin F.length => q31 G (F.get r) e ≠ 0) = {i, j} := by
          rw [hSpq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hiS hjS
          rcases hiS with rfl | rfl <;> rcases hjS with rfl | rfl
          · exact absurd rfl hij
          · rfl
          · ext r; simp [or_comm]
          · exact absurd rfl hij
        have h0 := hsum0 e
        have hsub : ∑ r : Fin F.length, cFull r * q31 G (F.get r) e =
            ∑ r ∈ ({i, j} : Finset (Fin F.length)), cFull r * q31 G (F.get r) e := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          have hr0 : q31 G (F.get r) e = 0 := by
            by_contra hnz
            have : r ∈ ({i, j} : Finset (Fin F.length)) := by
              rw [← hSij]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
            exact hr this
          rw [hr0, mul_zero]
        rw [hsub, Finset.sum_pair hij] at h0
        have h1z : ∀ z : ZMod 2, z ≠ 0 → z = 1 := fun z hz => by fin_cases z; exact absurd rfl hz; rfl
        rw [h1z _ hi, h1z _ hj, mul_one, mul_one] at h0
        have h2z : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact h2z _ _ h0
    have hall0 : ∀ i : Fin F.length, cFull i = 0 := by
      intro i
      have hrtg := hF_dual i i₀
      have hprop : ∀ a b : Fin F.length, Relation.ReflTransGen (q88 G F) a b → cFull a = cFull b := by
        intro a b h
        induction h with
        | refl => rfl
        | tail _ hstep ih => exact ih.trans (hstep_eq _ _ hstep)
      rw [hprop i i₀ hrtg]
      simp [cFull]
    ext j
    have := hall0 (idxEquiv j).val
    simpa [cFull, dif_neg (idxEquiv j).2] using this
  have hL_bij : Function.Bijective L := by
    refine ⟨hL_inj, ?_⟩
    have hfr_dom : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k := by
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin]
    have hfr_eq : Module.finrank (ZMod 2) (Fin k → ZMod 2) = Module.finrank (ZMod 2) (q58 G) := hfr_dom
    exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq |>.mp hL_inj
  refine ⟨k, b, hb_flow, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc⟩ := hL_bij.2 ⟨x, q144.mpr hx⟩
    refine ⟨c, fun e => ?_, fun c' hc' => ?_⟩
    · have := congr_arg (fun z : q58 G => z.val e) hc
      simpa [L] using this.symm
    · apply hL_inj
      apply Subtype.ext; ext e
      have h1 := congr_arg (fun z : q58 G => z.val e) hc
      simpa [L, hc' e] using h1.symm
  · intro e
    have hcard : Nat.card {j : Fin k // b j e ≠ 0} ≤
        (Finset.univ.filter fun i : Fin F.length => q31 G (F.get i) e ≠ 0).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_le_of_injective
        (fun j => ⟨(idxEquiv j.1).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩)
        (fun j₁ j₂ h => by
          have hv : (idxEquiv j₁.1).1 = (idxEquiv j₂.1).1 :=
            congr_arg (fun x : ↑(Finset.univ.filter fun i : Fin F.length => q31 G (F.get i) e ≠ 0) => x.1) h
          exact Subtype.ext (idxEquiv.injective (Subtype.ext hv)))
    exact hcard.trans (hF_exact2 e).le
  ·
    rw [Nat.card_eq_fintype_card]
    have hle : Fintype.card {j : Fin k // b j e₀ ≠ 0} ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
      have hm1 : (idxEquiv j₁).val ∈ ({i₀, i₁} : Finset (Fin F.length)) := by
        rw [← hS_e0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩
      have hm2 : (idxEquiv j₂).val ∈ ({i₀, i₁} : Finset (Fin F.length)) := by
        rw [← hS_e0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have h1 : (idxEquiv j₁).val = i₁ := hm1.resolve_left (idxEquiv j₁).2
      have h2 : (idxEquiv j₂).val = i₁ := hm2.resolve_left (idxEquiv j₂).2
      exact Subtype.ext (idxEquiv.injective (Subtype.ext (h1.trans h2.symm)))
    exact hle
def q6 (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
lemma q36 (a b c : Point) : q6 a b c = q6 b c a := by
  simp only [q6]; ring
lemma q57 (a b c : Point) : q6 b a c = -q6 a b c := by
  simp only [q6]; ring
lemma q155 (a b : Point) : q6 a a b = 0 := by
  simp only [q6]; ring
lemma q13 (a b : Point) : q6 a b b = 0 := by
  simp only [q6]; ring
lemma q12 (a b : Point) : q6 a b a = 0 := by
  simp only [q6]; ring
lemma q153 (p₀ p₁ p₂ w q₁ q₂ : Point) :
    q6 p₀ p₁ p₂ * q6 q₁ q₂ w =
      q6 p₁ p₂ w * q6 q₁ q₂ p₀ +
      q6 p₂ p₀ w * q6 q₁ q₂ p₁ +
      q6 p₀ p₁ w * q6 q₁ q₂ p₂ := by
  simp only [q6]; ring
def segPt (a b : Point) (t : ℝ) : Point :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)
lemma q18 (p q a b : Point) (t : ℝ) :
    q6 p q (segPt a b t) = (1 - t) * q6 p q a + t * q6 p q b := by
  simp only [q6, segPt]; ring
lemma q84 (a b : Point) (t : ℝ) : q6 a b (segPt a b t) = 0 := by
  simp only [q6, segPt]; ring
def q96 (a b : Point) : Set Point :=
  segPt a b '' Ioo 0 1
lemma q92 (a b : Point) : Continuous (segPt a b) := by
  unfold segPt
  fun_prop
lemma q157 {a b : Point} (hab : a ≠ b) : Function.Injective (segPt a b) := by
  intro t₁ t₂ h
  have h1 := congr_arg Prod.fst h
  have h2 := congr_arg Prod.snd h
  simp only [segPt] at h1 h2
  by_contra hne
  have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
  have hx : a.1 = b.1 := by
    have : (t₁ - t₂) * (b.1 - a.1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsub
    linarith
  have hy : a.2 = b.2 := by
    have : (t₁ - t₂) * (b.2 - a.2) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsub
    linarith
  exact hab (Prod.ext hx hy)
lemma q85 (a b : Point) : segPt a b 0 = a := by
  ext <;> simp [segPt]
lemma q126 (a b : Point) : segPt a b 1 = b := by
  ext <;> simp [segPt]
def q9 {n : ℕ} (pos : Fin n → Point) (C : List (Fin n)) : Prop :=
  3 ≤ C.length ∧ ∀ p ∈ q4 C, ∀ w ∈ C, w ≠ p.1 → w ≠ p.2 → 0 < q6 (pos p.1) (pos p.2) (pos w)
def q105 {n : ℕ} (pos : Fin n → Point) (C : List (Fin n)) : Set Point :=
  {q | ∀ p ∈ q4 C, 0 ≤ q6 (pos p.1) (pos p.2) q}
def q29 {n : ℕ} (pos : Fin n → Point) (C : List (Fin n)) : Set Point :=
  {q | ∀ p ∈ q4 C, 0 < q6 (pos p.1) (pos p.2) q}
lemma q76 {n : ℕ} (pos : Fin n → Point) (C : List (Fin n)) :
    IsOpen (q29 pos C) := by
  have heq : q29 pos C = ⋂ p ∈ (q4 C).toFinset, {q | 0 < q6 (pos p.1) (pos p.2) q} := by
    ext q; simp [q29]
  rw [heq]
  refine isOpen_biInter_finset fun p _ => ?_
  have hcont : Continuous (fun q : Point => q6 (pos p.1) (pos p.2) q) := by
    unfold q6; fun_prop
  exact isOpen_lt continuous_const hcont
lemma q87 {α : Type*} (v₀ v₁ v₂ : α) (t : List α) :
    q4 (v₀ :: v₁ :: v₂ :: t) = (v₀, v₁) :: (v₁, v₂) :: (v₂ :: t).zip (t ++ [v₀]) := by
  simp [q4]
lemma q113 {α : Type*} (v₀ v₂ : α) (t : List α) :
    q4 (v₀ :: v₂ :: t) = (v₀, v₂) :: (v₂ :: t).zip (t ++ [v₀]) := by
  simp [q4]
lemma q131 {n : ℕ} {pos : Fin n → Point} {v₀ v₁ v₂ : Fin n} {t : List (Fin n)}
    (ht : t ≠ []) (hnd : (v₀ :: v₁ :: v₂ :: t).Nodup)
    (hconv : q9 pos (v₀ :: v₁ :: v₂ :: t)) :
    q9 pos (v₀ :: v₂ :: t) := by
  have hm : 3 ≤ (v₀ :: v₂ :: t).length := by cases t with | nil => exact absurd rfl ht | cons _ _ => simp
  refine ⟨hm, fun p hp w hw hw1 hw2 => ?_⟩
  rw [q113] at hp
  rcases List.mem_cons.mp hp with rfl | hp_tail
  ·
    have hwt : w ∈ t := by
      rcases List.mem_cons.mp hw with rfl | h1
      · exact absurd rfl hw1
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact absurd rfl hw2
        · exact h2
    have hv01 : (v₀, v₁) ∈ q4 (v₀ :: v₁ :: v₂ :: t) := by simp [q4]
    have hv12 : (v₁, v₂) ∈ q4 (v₀ :: v₁ :: v₂ :: t) := by simp [q4]
    have hnd0 := List.nodup_cons.mp hnd
    have hnd1 := List.nodup_cons.mp hnd0.2
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hv0_ne_v2 : v₀ ≠ v₂ := fun h => hnd0.1 (by simp [h])
    have hv1_ne_v2 : v₁ ≠ v₂ := fun h => hnd1.1 (by simp [h])
    have hw_ne_v0 : w ≠ v₀ := fun h => hnd0.1 (by simp [← h, hwt])
    have hw_ne_v1 : w ≠ v₁ := fun h => hnd1.1 (by simp [← h, hwt])
    have hw_ne_v2 : w ≠ v₂ := fun h => hnd2.1 (by rwa [← h])
    have hA : 0 < q6 (pos v₀) (pos v₁) (pos v₂) :=
      hconv.2 (v₀, v₁) hv01 v₂ (by simp) hv0_ne_v2.symm hv1_ne_v2.symm
    have ha2 : 0 < q6 (pos v₀) (pos v₁) (pos w) :=
      hconv.2 (v₀, v₁) hv01 w (by simp [hwt]) hw_ne_v0 hw_ne_v1
    have ha0 : 0 < q6 (pos v₁) (pos v₂) (pos w) :=
      hconv.2 (v₁, v₂) hv12 w (by simp [hwt]) hw_ne_v1 hw_ne_v2
    by_contra hle; push Not at hle
    have ha1 : 0 ≤ q6 (pos v₂) (pos v₀) (pos w) := by
      have := q57 (pos v₀) (pos v₂) (pos w); linarith
    have hmC : 2 ≤ (v₀ :: v₁ :: v₂ :: t).length := by simp
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (show w ∈ v₀ :: v₁ :: v₂ :: t by simp [hwt])
    let w_next := (v₀ :: v₁ :: v₂ :: t).get ⟨(k.val + 1) % (v₀ :: v₁ :: v₂ :: t).length, Nat.mod_lt _ (by simp)⟩
    have hwn_cyc : (w, w_next) ∈ q4 (v₀ :: v₁ :: v₂ :: t) :=
      (q7 hmC w w_next).mpr ⟨k, hk, rfl⟩
    have hCinj := List.nodup_iff_injective_get.mp hnd
    have hwn_ne_v1 : w_next ≠ v₁ := by
      intro heq
      have hidx : (⟨(k.val + 1) % (v₀ :: v₁ :: v₂ :: t).length, Nat.mod_lt _ (by simp)⟩ : Fin (v₀ :: v₁ :: v₂ :: t).length) =
          ⟨1, by simp⟩ := hCinj heq
      have hval := congr_arg Fin.val hidx; dsimp only at hval
      have hk0 : k.val = 0 := by
        have hklt := k.isLt
        by_cases h1 : k.val + 1 < (v₀ :: v₁ :: v₂ :: t).length
        · rw [Nat.mod_eq_of_lt h1] at hval; omega
        · have : k.val + 1 = (v₀ :: v₁ :: v₂ :: t).length := by omega
          rw [this, Nat.mod_self] at hval; omega
      have : k = ⟨0, by simp⟩ := Fin.ext hk0
      rw [this] at hk; exact hw_ne_v0 hk.symm
    have hwn_ne_v2 : w_next ≠ v₂ := by
      intro heq
      have hidx : (⟨(k.val + 1) % (v₀ :: v₁ :: v₂ :: t).length, Nat.mod_lt _ (by simp)⟩ : Fin (v₀ :: v₁ :: v₂ :: t).length) =
          ⟨2, by simp⟩ := hCinj heq
      have hval := congr_arg Fin.val hidx; dsimp only at hval
      have hk1 : k.val = 1 := by
        have hklt := k.isLt
        by_cases h1 : k.val + 1 < (v₀ :: v₁ :: v₂ :: t).length
        · rw [Nat.mod_eq_of_lt h1] at hval; omega
        · have : k.val + 1 = (v₀ :: v₁ :: v₂ :: t).length := by omega
          rw [this, Nat.mod_self] at hval; omega
      have : k = ⟨1, by simp⟩ := Fin.ext hk1
      rw [this] at hk; exact hw_ne_v1 hk.symm
    have ho0 : 0 ≤ q6 (pos w) (pos w_next) (pos v₀) := by
      by_cases h0 : v₀ = w_next
      · rw [h0, q13]
      · exact (hconv.2 (w, w_next) hwn_cyc v₀ (by simp) hw_ne_v0.symm h0).le
    have ho1 : 0 < q6 (pos w) (pos w_next) (pos v₁) :=
      hconv.2 (w, w_next) hwn_cyc v₁ (by simp) hw_ne_v1.symm hwn_ne_v1.symm
    have ho2 : 0 < q6 (pos w) (pos w_next) (pos v₂) :=
      hconv.2 (w, w_next) hwn_cyc v₂ (by simp) hw_ne_v2.symm hwn_ne_v2.symm
    have hbar := q153 (pos v₀) (pos v₁) (pos v₂) (pos w) (pos w) (pos w_next)
    rw [q12, mul_zero] at hbar
    nlinarith
  ·
    have hp_old : p ∈ q4 (v₀ :: v₁ :: v₂ :: t) := by
      rw [q87]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp_tail)
    have hw_old : w ∈ v₀ :: v₁ :: v₂ :: t := by
      rcases List.mem_cons.mp hw with rfl | h1
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)
    exact hconv.2 p hp_old w hw_old hw1 hw2
lemma q86 (a b : Point) : toC a - toC b ≠ 0 ↔ a ≠ b := by
  constructor
  · intro h heq; subst heq; exact h (sub_self _)
  · intro h heq; apply h
    have h1 := sub_eq_zero.mp heq
    exact Prod.ext (congr_arg Complex.re h1) (congr_arg Complex.im h1)
lemma q187 (a b q : Point) :
    ((toC b - toC q) / (toC a - toC q)).im = q6 q a b / ‖toC a - toC q‖ ^ 2 := by
  have hsub1 : toC a - toC q = ⟨a.1 - q.1, a.2 - q.2⟩ := by apply Complex.ext <;> simp [toC]
  have hsub2 : toC b - toC q = ⟨b.1 - q.1, b.2 - q.2⟩ := by apply Complex.ext <;> simp [toC]
  rw [hsub1, hsub2, Complex.div_im, Complex.normSq_eq_norm_sq]
  simp only [q6]
  ring
lemma q69 {z : ℂ} (hz : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]; exact div_pos hz (norm_pos_iff.mpr hne)
  have hmem := Complex.arg_mem_Ioc z
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hsin_le : Real.sin z.arg ≤ 0 := by
      have : Real.sin z.arg = -Real.sin (-z.arg) := by rw [Real.sin_neg, neg_neg]
      rw [this]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -z.arg by linarith) (show -z.arg ≤ Real.pi by linarith [hmem.1])]
    linarith
  · exact lt_of_le_of_ne hmem.2 (fun hpi => by rw [hpi, Real.sin_pi] at hsin; linarith)
lemma q78 {a b q : Point} (h : 0 < q6 a b q) :
    0 < q90 (toC a - toC q) (toC b - toC q) ∧ q90 (toC a - toC q) (toC b - toC q) < Real.pi := by
  have ha : toC a - toC q ≠ 0 := (q86 a q).mpr (fun heq => by subst heq; rw [q12] at h; linarith)
  have hnorm : 0 < ‖toC a - toC q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have him : 0 < ((toC b - toC q) / (toC a - toC q)).im := by
    rw [q187, q36]; exact div_pos h hnorm
  rw [q81]
  exact q69 him
lemma q72 {a b q : Point} (h : q6 a b q ≠ 0) :
    q90 (toC b - toC q) (toC a - toC q) = -q90 (toC a - toC q) (toC b - toC q) := by
  have ha : toC a - toC q ≠ 0 := (q86 a q).mpr (fun heq => by subst heq; exact h (q12 _ _))
  have him_ne : ((toC b - toC q) / (toC a - toC q)).im ≠ 0 := by
    rw [q187, q36]
    exact div_ne_zero h (sq_pos_of_pos (norm_pos_iff.mpr ha)).ne'
  rw [q81, q81]
  have hinv : (toC a - toC q) / (toC b - toC q) = ((toC b - toC q) / (toC a - toC q))⁻¹ := by
    rw [inv_div]
  rw [hinv, Complex.arg_inv]
  rw [if_neg]
  intro hpi
  have := (Complex.arg_eq_pi_iff.mp hpi).2
  exact him_ne this
lemma q118 {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hlt : |w.arg - z.arg| < Real.pi) :
    q90 z w = w.arg - z.arg := by
  have hab : |q90 z w| ≤ Real.pi := by rw [q81]; exact Complex.abs_arg_le_pi _
  have hS_lt : |q90 z w - (w.arg - z.arg)| < 2 * Real.pi := by
    have h1 := abs_sub (q90 z w) (w.arg - z.arg)
    linarith
  have hexp : Complex.exp (((q90 z w - (w.arg - z.arg) : ℝ) : ℂ) * Complex.I) = 1 := by
    have hz_exp : Complex.exp ((z.arg : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
      have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
      rw [eq_div_iff hnz, mul_comm]; exact Complex.norm_mul_exp_arg_mul_I z
    have hw_exp : Complex.exp ((w.arg : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
      have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
      rw [eq_div_iff hnw, mul_comm]; exact Complex.norm_mul_exp_arg_mul_I w
    simp only [Complex.ofReal_sub, sub_mul, Complex.exp_sub, q101 hz hw, hz_exp, hw_exp]
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
    simp only [norm_div, Complex.ofReal_div]
    field_simp [hz, hw, hnz, hnw]
  linarith [q66 hexp hS_lt]
lemma q173 (z w c : ℂ) (hc : c ≠ 0) : q90 (z / c) (w / c) = q90 z w := by
  rw [q81, q81, div_div_div_cancel_right₀ hc]
lemma q178 {α : Type*} (g : α → ℝ) :
    ∀ C : List α, ((q4 C).map fun p => g p.2 - g p.1).sum = 0
  | [] => by simp [q4]
  | [a] => by simp [q4]
  | a :: b :: t => by
    have haux : ∀ (x : α) (l : List α),
        ((List.zip (x :: l) (l ++ [a])).map fun p => g p.2 - g p.1).sum = g a - g x := by
      intro x l
      induction l generalizing x with
      | nil => simp
      | cons y r ih =>
        simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.sum_cons, ih y]
        ring
    simp only [q4, haux a (b :: t), sub_self]
noncomputable def q62 {n : ℕ} (pos : Fin n → Point) (C : List (Fin n)) (q : Point) : ℝ :=
  ((q4 C).map fun p => q90 (toC (pos p.1) - toC q) (toC (pos p.2) - toC q)).sum
lemma q24 {n : ℕ} {pos : Fin n → Point} {C : List (Fin n)}
    (hconv : q9 pos C) {q : Point} (hq : q ∉ q105 pos C) :
    q62 pos C q = 0 := by
  simp only [q105, Set.mem_ofPred_eq, not_forall, not_le] at hq
  obtain ⟨⟨u, w⟩, huw_mem, huw_neg⟩ := hq
  let dir : ℂ := toC (pos w) - toC (pos u)
  have hdir_ne : dir ≠ 0 := (q86 (pos w) (pos u)).mpr (fun heq => by
    have : q6 (pos u) (pos w) q = 0 := by rw [heq, q155]
    linarith)
  have hnorm_dir : 0 < ‖dir‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdir_ne)
  have hall_im_pos : ∀ v ∈ C, 0 < ((toC (pos v) - toC q) / dir).im := by
    intro v hv
    have hor_v : 0 ≤ q6 (pos u) (pos w) (pos v) := by
      by_cases h1 : v = u
      · rw [h1, q12]
      · by_cases h2 : v = w
        · rw [h2, q13]
        · exact (hconv.2 (u, w) huw_mem v hv h1 h2).le
    have him : ((toC (pos v) - toC q) / dir).im =
        (q6 (pos u) (pos w) (pos v) - q6 (pos u) (pos w) q) / ‖dir‖ ^ 2 := by
      have h1 : toC (pos v) - toC q = ⟨(pos v).1 - q.1, (pos v).2 - q.2⟩ := by apply Complex.ext <;> simp [toC]
      have h2 : dir = ⟨(pos w).1 - (pos u).1, (pos w).2 - (pos u).2⟩ := by apply Complex.ext <;> simp [dir, toC]
      rw [h1, h2, Complex.div_im, Complex.normSq_eq_norm_sq]
      simp only [q6]; ring
    rw [him]
    exact div_pos (by linarith) hnorm_dir
  let g : Fin n → ℝ := fun v => ((toC (pos v) - toC q) / dir).arg
  have hmemC : ∀ p ∈ q4 C, p.1 ∈ C ∧ p.2 ∈ C := by
    intro ⟨p1, p2⟩ hp
    have hm2 : 2 ≤ C.length := by have := hconv.1; omega
    obtain ⟨k, rfl, rfl⟩ := (q7 hm2 p1 p2).mp hp
    exact ⟨List.get_mem C _, List.get_mem C _⟩
  have hmap : (q4 C).map (fun p => q90 (toC (pos p.1) - toC q) (toC (pos p.2) - toC q)) =
      (q4 C).map (fun p => g p.2 - g p.1) := by
    refine List.map_congr_left fun p hp => ?_
    have h1 := hall_im_pos p.1 (hmemC p hp).1
    have h2 := hall_im_pos p.2 (hmemC p hp).2
    have hne1 : (toC (pos p.1) - toC q) / dir ≠ 0 := fun h => by simp [h] at h1
    have hne2 : (toC (pos p.2) - toC q) / dir ≠ 0 := fun h => by simp [h] at h2
    have ha1 := q69 h1
    have ha2 := q69 h2
    rw [← q173 _ _ dir hdir_ne]
    exact q118 hne1 hne2 (abs_lt.mpr ⟨by linarith [ha1.1, ha2.2], by linarith [ha1.2, ha2.1]⟩)
  rw [q62, hmap, q178]
lemma q77 {a b c q : Point}
    (hab : 0 < q6 a b q) (hbc : 0 < q6 b c q) (hca : 0 < q6 c a q) :
    q90 (toC a - toC q) (toC b - toC q) +
    q90 (toC b - toC q) (toC c - toC q) +
    q90 (toC c - toC q) (toC a - toC q) = 2 * Real.pi := by
  have h1 := q78 hab
  have h2 := q78 hbc
  have h3 := q78 hca
  have ha : toC a - toC q ≠ 0 := (q86 a q).mpr (fun h => by subst h; rw [q12] at hab; linarith)
  have hb : toC b - toC q ≠ 0 := (q86 b q).mpr (fun h => by subst h; rw [q13] at hab; linarith)
  have hc : toC c - toC q ≠ 0 := (q86 c q).mpr (fun h => by subst h; rw [q13] at hbc; linarith)
  set S := q90 (toC a - toC q) (toC b - toC q) +
    q90 (toC b - toC q) (toC c - toC q) + q90 (toC c - toC q) (toC a - toC q)
  have hexp : Complex.exp (((S - 2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have hexpS : Complex.exp ((S : ℂ) * Complex.I) = 1 := by
      simp only [S, Complex.ofReal_add, add_mul, Complex.exp_add,
        q101 ha hb, q101 hb hc, q101 hc ha]
      have hna : (‖toC a - toC q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ha).ne'
      have hnb : (‖toC b - toC q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
      have hnc : (‖toC c - toC q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hc).ne'
      simp only [norm_div, Complex.ofReal_div]
      field_simp [ha, hb, hc, hna, hnb, hnc]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexpS, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have : (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I := rfl
    rw [this, Complex.exp_two_pi_mul_I, div_one]
  have hlt : |S - 2 * Real.pi| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith [q66 hexp hlt]
lemma q28 {n : ℕ} {pos : Fin n → Point} :
    ∀ {C : List (Fin n)}, C.Nodup → q9 pos C →
      ∀ {q : Point}, q ∈ q29 pos C →
        (∀ u ∈ C, ∀ w ∈ C, u ≠ w → q6 (pos u) (pos w) q ≠ 0) →
        q62 pos C q = 2 * Real.pi := by
  intro C
  induction hlen : C.length using Nat.strong_induction_on generalizing C with
  | h k ih =>
    intro hnd hconv q hq havoid
    cases C with
    | nil => have := hconv.1; simp at this
    | cons v₀ r₀ =>
      cases r₀ with
      | nil => have := hconv.1; simp at this
      | cons v₁ r₁ =>
        cases r₁ with
        | nil => have := hconv.1; simp at this
        | cons v₂ t =>
          cases t with
          | nil =>
            have h1 : 0 < q6 (pos v₀) (pos v₁) q := hq (v₀, v₁) (by simp [q4])
            have h2 : 0 < q6 (pos v₁) (pos v₂) q := hq (v₁, v₂) (by simp [q4])
            have h3 : 0 < q6 (pos v₂) (pos v₀) q := hq (v₂, v₀) (by simp [q4])
            simpa [q62, q4, add_assoc] using q77 h1 h2 h3
          | cons v₃ t' =>
            let C' := v₀ :: v₂ :: v₃ :: t'
            have hC'_nd : C'.Nodup := by
              have h0 := List.nodup_cons.mp hnd
              have h1 := List.nodup_cons.mp h0.2
              exact List.nodup_cons.mpr ⟨fun hm => h0.1 (List.mem_cons_of_mem _ hm), h1.2⟩
            have hC'_conv : q9 pos C' :=
              q131 (List.cons_ne_nil v₃ t') hnd hconv
            have hv02_ne : v₀ ≠ v₂ := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
            have hdiag_ne : q6 (pos v₀) (pos v₂) q ≠ 0 :=
              havoid v₀ (by simp) v₂ (by simp) hv02_ne
            have hadd : q62 pos (v₀ :: v₁ :: v₂ :: v₃ :: t') q =
                q62 pos [v₀, v₁, v₂] q + q62 pos C' q := by
              unfold q62
              dsimp only [C']
              rw [q87, q113]
              simp only [q4, List.zip_cons_cons, List.zip_nil_right, List.cons_append,
                List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have hanti := q72 hdiag_ne
              linarith
            have hT_conv : q9 pos [v₀, v₁, v₂] := by
              have h0 := List.nodup_cons.mp hnd
              have h1 := List.nodup_cons.mp h0.2
              have hv01_ne : v₀ ≠ v₁ := fun h => h0.1 (by simp [h])
              have hv12_ne : v₁ ≠ v₂ := fun h => h1.1 (by simp [h])
              have ho : 0 < q6 (pos v₀) (pos v₁) (pos v₂) :=
                hconv.2 (v₀, v₁) (by simp [q4]) v₂ (by simp) hv02_ne.symm hv12_ne.symm
              refine ⟨by simp, fun p hp w hw hw1 hw2 => ?_⟩
              simp only [q4, List.cons_append, List.nil_append, List.zip_cons_cons,
                List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
              all_goals first
                | exact absurd rfl hw1 | exact absurd rfl hw2
                | exact ho
                | (rw [← q36]; exact ho)
                | (rw [q36]; exact ho)
            rw [hadd]
            rcases lt_or_gt_of_ne hdiag_ne with hneg | hpos
            ·
              have hqT : q62 pos [v₀, v₁, v₂] q = 2 * Real.pi := by
                have h1 : 0 < q6 (pos v₀) (pos v₁) q := hq (v₀, v₁) (by simp [q4])
                have h2 : 0 < q6 (pos v₁) (pos v₂) q := hq (v₁, v₂) (by simp [q4])
                have h3 : 0 < q6 (pos v₂) (pos v₀) q := by rw [q57]; linarith
                simpa [q62, q4, add_assoc] using q77 h1 h2 h3
              have hqC' : q ∉ q105 pos C' := fun hm => by
                have := hm (v₀, v₂) (by simp [C', q4]); linarith
              rw [hqT, q24 hC'_conv hqC', add_zero]
            ·
              have hqT : q ∉ q105 pos [v₀, v₁, v₂] := fun hm => by
                have := hm (v₂, v₀) (by simp [q4])
                rw [q57] at this; linarith
              have hqC' : q ∈ q29 pos C' := by
                intro p hp
                rw [q113] at hp
                rcases List.mem_cons.mp hp with rfl | hp_tail
                · exact hpos
                · exact hq p (by rw [q87]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp_tail))
              have hC'_lt : C'.length < k := by simp [C'] at hlen ⊢; omega
              have hC'_avoid : ∀ u ∈ C', ∀ w ∈ C', u ≠ w → q6 (pos u) (pos w) q ≠ 0 := by
                intro u hu w hw huw
                have hu' : u ∈ v₀ :: v₁ :: v₂ :: v₃ :: t' := by
                  rcases List.mem_cons.mp hu with rfl | h1; simp; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)
                have hw' : w ∈ v₀ :: v₁ :: v₂ :: v₃ :: t' := by
                  rcases List.mem_cons.mp hw with rfl | h1; simp; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)
                exact havoid u hu' w hw' huw
              rw [q24 hT_conv hqT, zero_add]
              exact ih C'.length hC'_lt rfl hC'_nd hC'_conv hqC' hC'_avoid
lemma q63 {n : ℕ} {pos : Fin n → Point} (hpos : Function.Injective pos)
    {U : Set Point} (hU_open : IsOpen U) {p : Point} (hpU : p ∈ U) :
    ∃ q ∈ U, ∀ u v : Fin n, u ≠ v → q6 (pos u) (pos v) q ≠ 0 := by
  let γ : ℝ → Point := fun t => (p.1 + t, p.2 + t ^ 2)
  have hγ_cont : Continuous γ := by unfold γ; fun_prop
  have hγ0 : γ 0 ∈ U := by simpa [γ] using hpU
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hU_open.preimage hγ_cont) 0 hγ0
  have hfin_bad : Set.Finite {t : ℝ | ∃ u v : Fin n, u ≠ v ∧ q6 (pos u) (pos v) (γ t) = 0} := by
    have hsub : {t : ℝ | ∃ u v : Fin n, u ≠ v ∧ q6 (pos u) (pos v) (γ t) = 0} =
        ⋃ (uv : {uv : Fin n × Fin n // uv.1 ≠ uv.2}), {t : ℝ | q6 (pos uv.1.1) (pos uv.1.2) (γ t) = 0} := by
      ext t; simp
    rw [hsub]
    refine Set.finite_iUnion fun ⟨⟨u, v⟩, huv⟩ => ?_
    let A : ℝ := (pos v).1 - (pos u).1
    let B : ℝ := -((pos v).2 - (pos u).2)
    let C : ℝ := q6 (pos u) (pos v) p
    have hAB : A ≠ 0 ∨ B ≠ 0 := by
      by_contra h; push Not at h
      exact huv (hpos (Prod.ext (by dsimp only [A] at h; linarith) (by dsimp only [B] at h; linarith)))
    have heq_poly : ∀ t : ℝ, q6 (pos u) (pos v) (γ t) =
        Polynomial.eval t (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C) := by
      intro t; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, q6, γ, A, B, C]; ring
    let P : Polynomial ℝ := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
    have hP_ne : P ≠ 0 := by
      intro hP0
      rcases hAB with hA | hB
      · have h2 : P.coeff 2 = A := by simp [P]
        rw [hP0, Polynomial.coeff_zero] at h2; exact hA h2.symm
      · have h1 : P.coeff 1 = B := by simp [P]
        rw [hP0, Polynomial.coeff_zero] at h1; exact hB h1.symm
    have hsubP : {t : ℝ | q6 (pos u) (pos v) (γ t) = 0} ⊆ (P.roots.toFinset : Set ℝ) := by
      intro t ht
      change q6 (pos u) (pos v) (γ t) = 0 at ht
      rw [heq_poly t] at ht
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ht))
    exact (Finset.finite_toSet _).subset hsubP
  have hinf : (Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ_pos
  obtain ⟨t, ht_Ioo, ht_good⟩ := (hinf.sdiff hfin_bad).nonempty
  refine ⟨γ t, ?_, fun u v huv => ?_⟩
  · apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]
    exact ht_Ioo.2
  · intro hor
    exact ht_good ⟨u, v, huv, hor⟩
structure q10 {n : ℕ} (G : SimpleGraph (Fin n)) where
  pos : Fin n → Point
  pos_inj : Function.Injective pos
  outer : List (Fin n)
  inner : List (List (Fin n))
  outer_cyc : q60 G outer
  inner_cyc : ∀ F ∈ inner, q60 G F
  outer_conv : q9 pos outer
  inner_conv : ∀ F ∈ inner, q9 pos F
  edge_outer : ∀ u v : Fin n, (u, v) ∈ q4 outer →
    (v, u) ∉ q4 outer ∧
    (Finset.univ.filter fun i : Fin inner.length => (u, v) ∈ q4 (inner.get i)).card = 1 ∧
    (Finset.univ.filter fun i : Fin inner.length => (v, u) ∈ q4 (inner.get i)).card = 0
  edge_inner : ∀ u v : Fin n, G.Adj u v →
    (u, v) ∉ q4 outer → (v, u) ∉ q4 outer →
    (Finset.univ.filter fun i : Fin inner.length => (u, v) ∈ q4 (inner.get i)).card = 1
  euler_len : (outer :: inner).length = Module.finrank (ZMod 2) (q58 G) + 1
  dual_conn : q117 G (outer :: inner)
lemma q49 {n : ℕ} {G : SimpleGraph (Fin n)} {C : List (Fin n)} (hC : q60 G C)
    {u v : Fin n} (huv : (u, v) ∈ q4 C) : (v, u) ∉ q4 C := by
  have hm3 := hC.1
  have hm2 : 2 ≤ C.length := by omega
  have hCinj := List.nodup_iff_injective_get.mp hC.2.1
  intro hvu
  obtain ⟨k, hk1, hk2⟩ := (q7 hm2 u v).mp huv
  obtain ⟨l, hl1, hl2⟩ := (q7 hm2 v u).mp hvu
  have hlk : l = ⟨(k.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := hCinj (hl1.trans hk2.symm)
  have hk_eq : (⟨(l.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = k :=
    hCinj (hl2.trans hk1.symm)
  have hval := congr_arg Fin.val hk_eq
  rw [hlk] at hval; dsimp only at hval
  rw [Nat.mod_add_mod] at hval
  have hklt := k.isLt
  by_cases h1 : k.val + 2 < C.length
  · rw [show k.val + 1 + 1 = k.val + 2 by omega, Nat.mod_eq_of_lt h1] at hval; omega
  · have h2 : k.val + 1 + 1 = (k.val + 2 - C.length) + C.length := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
theorem q102 {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : q10 G) (e₀ : Edge G) : q171 G e₀ := by
  refine q125 (D.outer :: D.inner) ?_ D.euler_len ?_ D.dual_conn e₀
  · intro C hC
    rcases List.mem_cons.mp hC with rfl | hC'
    · exact D.outer_cyc
    · exact D.inner_cyc C hC'
  · intro e
    set u := e.val.1
    set v := e.val.2
    have huv_adj : G.Adj u v := e.2.2
    have hcf_iff : ∀ C : List (Fin n), q31 G C e ≠ 0 ↔ (u, v) ∈ q4 C ∨ (v, u) ∈ q4 C := by
      intro C; unfold q31; split_ifs with h
      · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
      · exact ⟨fun h0 => absurd rfl h0, fun hm => absurd hm h⟩
    have hsplit : (Finset.univ.filter fun i : Fin (D.outer :: D.inner).length =>
          q31 G ((D.outer :: D.inner).get i) e ≠ 0).card =
        (if (u, v) ∈ q4 D.outer ∨ (v, u) ∈ q4 D.outer then 1 else 0) +
        (Finset.univ.filter fun i : Fin D.inner.length =>
          (u, v) ∈ q4 (D.inner.get i) ∨ (v, u) ∈ q4 (D.inner.get i)).card := by
      let S := Finset.univ.filter fun i : Fin (D.outer :: D.inner).length =>
        q31 G ((D.outer :: D.inner).get i) e ≠ 0
      let i0 : Fin (D.outer :: D.inner).length := ⟨0, by simp⟩
      have h0_iff : i0 ∈ S ↔ (u, v) ∈ q4 D.outer ∨ (v, u) ∈ q4 D.outer := by
        simp [S, i0, hcf_iff]
      have hrest : (S.erase i0).card =
          (Finset.univ.filter fun i : Fin D.inner.length =>
            (u, v) ∈ q4 (D.inner.get i) ∨ (v, u) ∈ q4 (D.inner.get i)).card := by
        symm
        refine Finset.card_nbij (fun i : Fin D.inner.length => ⟨i.val + 1, by simp [i.isLt]⟩) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_coe, Finset.mem_erase]
          refine ⟨by intro h; have := congr_arg Fin.val h; simp [i0] at this, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcf_iff _).mpr ?_⟩
          exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_erase] at hj
          have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
          refine ⟨⟨j.val - 1, by have := j.isLt; simp at this; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hmem := (hcf_iff _).mp (Finset.mem_filter.mp hj.2).2
          have hget : (D.outer :: D.inner).get j = D.inner.get ⟨j.val - 1, by have := j.isLt; simp at this; omega⟩ := by
            rcases j with ⟨k, hk⟩
            cases k with
            | zero => exact absurd rfl hj0
            | succ k' => rfl
          rwa [← hget]
      by_cases h0 : i0 ∈ S
      · rw [if_pos (h0_iff.mp h0), ← hrest, ← Finset.card_erase_add_one h0, add_comm]
      · rw [if_neg (mt h0_iff.mpr h0), zero_add, ← hrest, Finset.erase_eq_of_notMem h0]
    rw [hsplit]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin D.inner.length => (u, v) ∈ q4 (D.inner.get i))
        (Finset.univ.filter fun i : Fin D.inner.length => (v, u) ∈ q4 (D.inner.get i)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact q49 (D.inner_cyc _ (List.get_mem _ _))
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : (Finset.univ.filter fun i : Fin D.inner.length =>
          (u, v) ∈ q4 (D.inner.get i) ∨ (v, u) ∈ q4 (D.inner.get i)).card =
        (Finset.univ.filter fun i : Fin D.inner.length => (u, v) ∈ q4 (D.inner.get i)).card +
        (Finset.univ.filter fun i : Fin D.inner.length => (v, u) ∈ q4 (D.inner.get i)).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext i; simp
    rw [hunion]
    by_cases h1 : (u, v) ∈ q4 D.outer
    · obtain ⟨_, hc1, hc2⟩ := D.edge_outer u v h1
      rw [if_pos (Or.inl h1), hc1, hc2]
    · by_cases h2 : (v, u) ∈ q4 D.outer
      · obtain ⟨_, hc1, hc2⟩ := D.edge_outer v u h2
        rw [if_pos (Or.inr h2), hc1, hc2]
      · rw [if_neg (by tauto), D.edge_inner u v huv_adj h1 h2, D.edge_inner v u huv_adj.symm h2 h1]
lemma q97 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    {q : Point} (hq : ∀ u v : Fin n, u ≠ v → q6 (D.pos u) (D.pos v) q ≠ 0) :
    (∑ i : Fin D.inner.length, q62 D.pos (D.inner.get i) q) = q62 D.pos D.outer q := by
  let w : Fin n × Fin n → ℝ := fun p => q90 (toC (D.pos p.1) - toC q) (toC (D.pos p.2) - toC q)
  have hcyc_nodup : ∀ C : List (Fin n), q60 G C → (q4 C).Nodup := by
    intro C hC
    have hm2 : 2 ≤ C.length := by have := hC.1; omega
    cases C with
    | nil => simp at hm2
    | cons a t =>
      cases t with
      | nil => simp at hm2
      | cons b r =>
        simp only [q4]
        exact List.Nodup.of_map Prod.fst (by
          have hlen : (a :: b :: r).length = ((b :: r) ++ [a]).length := by simp
          rw [List.map_fst_zip (le_of_eq hlen)]
          exact hC.2.1)
  have hwind_sum : ∀ C : List (Fin n), q60 G C →
      q62 D.pos C q = ∑ p : Fin n × Fin n, if p ∈ q4 C then w p else 0 := by
    intro C hC
    unfold q62
    rw [← List.sum_toFinset _ (hcyc_nodup C hC)]
    rw [← Finset.sum_filter]
    congr 1; ext p; simp
  rw [hwind_sum D.outer D.outer_cyc]
  have hinner_rw : (∑ i : Fin D.inner.length, q62 D.pos (D.inner.get i) q) =
      ∑ p : Fin n × Fin n,
        ((Finset.univ.filter fun i : Fin D.inner.length => p ∈ q4 (D.inner.get i)).card : ℝ) * w p := by
    calc (∑ i : Fin D.inner.length, q62 D.pos (D.inner.get i) q)
        = ∑ i : Fin D.inner.length, ∑ p : Fin n × Fin n, if p ∈ q4 (D.inner.get i) then w p else 0 := by
            refine Finset.sum_congr rfl fun i _ => hwind_sum _ (D.inner_cyc _ (List.get_mem _ _))
      _ = ∑ p : Fin n × Fin n, ∑ i : Fin D.inner.length, if p ∈ q4 (D.inner.get i) then w p else 0 :=
            Finset.sum_comm
      _ = ∑ p : Fin n × Fin n,
            ((Finset.univ.filter fun i : Fin D.inner.length => p ∈ q4 (D.inner.get i)).card : ℝ) * w p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hinner_rw]
  suffices hdiff : (∑ p : Fin n × Fin n,
      (((Finset.univ.filter fun i : Fin D.inner.length => p ∈ q4 (D.inner.get i)).card : ℝ) -
        (if p ∈ q4 D.outer then 1 else 0)) * w p) = 0 by
    have hexp : (∑ p : Fin n × Fin n,
        (((Finset.univ.filter fun i : Fin D.inner.length => p ∈ q4 (D.inner.get i)).card : ℝ) -
          (if p ∈ q4 D.outer then 1 else 0)) * w p) =
      (∑ p : Fin n × Fin n,
        ((Finset.univ.filter fun i : Fin D.inner.length => p ∈ q4 (D.inner.get i)).card : ℝ) * w p) -
      (∑ p : Fin n × Fin n, if p ∈ q4 D.outer then w p else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    linarith
  let f : Fin n × Fin n → ℝ := fun p =>
    (((Finset.univ.filter fun i : Fin D.inner.length => p ∈ q4 (D.inner.get i)).card : ℝ) -
      (if p ∈ q4 D.outer then 1 else 0)) * w p
  have hpair : ∀ p : Fin n × Fin n, f p + f p.swap = 0 := by
    rintro ⟨u, v⟩
    by_cases hadj : G.Adj u v
    · have huv_ne : u ≠ v := G.ne_of_adj hadj
      by_cases h1 : (u, v) ∈ q4 D.outer
      · obtain ⟨h2, hc1, hc2⟩ := D.edge_outer u v h1
        dsimp only [f, Prod.swap_prod_mk]
        rw [if_pos h1, if_neg h2, hc1, hc2]; norm_num
      · by_cases h2 : (v, u) ∈ q4 D.outer
        · obtain ⟨_, hc1, hc2⟩ := D.edge_outer v u h2
          dsimp only [f, Prod.swap_prod_mk]
          rw [if_neg h1, if_pos h2, hc1, hc2]; norm_num
        · have hc1 := D.edge_inner u v hadj h1 h2
          have hc2 := D.edge_inner v u hadj.symm h2 h1
          dsimp only [f, Prod.swap_prod_mk]
          rw [if_neg h1, if_neg h2, hc1, hc2]
          have hanti := q72 (hq u v huv_ne)
          simp only [w] at hanti ⊢
          norm_num; linarith
    ·
      have h0_out1 : (u, v) ∉ q4 D.outer := fun hm => hadj (D.outer_cyc.2.2 _ hm)
      have h0_out2 : (v, u) ∉ q4 D.outer := fun hm => hadj (D.outer_cyc.2.2 _ hm).symm
      have h0_in1 : (Finset.univ.filter fun i : Fin D.inner.length => (u, v) ∈ q4 (D.inner.get i)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hm => hadj ((D.inner_cyc _ (List.get_mem _ _)).2.2 _ hm))
      have h0_in2 : (Finset.univ.filter fun i : Fin D.inner.length => (v, u) ∈ q4 (D.inner.get i)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hm => hadj ((D.inner_cyc _ (List.get_mem _ _)).2.2 _ hm).symm)
      dsimp only [f, Prod.swap_prod_mk]
      rw [if_neg h0_out1, if_neg h0_out2, h0_in1, h0_in2]; norm_num
  have h2sum : (∑ p : Fin n × Fin n, f p) + (∑ p : Fin n × Fin n, f p.swap) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => hpair p
  have hswap : (∑ p : Fin n × Fin n, f p.swap) = ∑ p : Fin n × Fin n, f p := by
    refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun p => rfl
  linarith
theorem q38 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    {i j : Fin D.inner.length} (hij : i ≠ j) :
    Disjoint (q29 D.pos (D.inner.get i)) (q29 D.pos (D.inner.get j)) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hopen : IsOpen (q29 D.pos (D.inner.get i) ∩ q29 D.pos (D.inner.get j)) :=
    (q76 D.pos _).inter (q76 D.pos _)
  obtain ⟨q, ⟨hqi, hqj⟩, hq_avoid⟩ := q63 D.pos_inj hopen ⟨hpi, hpj⟩
  have hbal := q97 D hq_avoid
  have hterm_nonneg : ∀ k : Fin D.inner.length, 0 ≤ q62 D.pos (D.inner.get k) q := by
    intro k
    by_cases hqk : q ∈ q105 D.pos (D.inner.get k)
    · have hqk_open : q ∈ q29 D.pos (D.inner.get k) := fun e he =>
        lt_of_le_of_ne (hqk e he) (hq_avoid e.1 e.2 (G.ne_of_adj ((D.inner_cyc _ (List.get_mem _ _)).2.2 e he))).symm
      rw [q28 (D.inner_cyc _ (List.get_mem _ _)).2.1
        (D.inner_conv _ (List.get_mem _ _)) hqk_open (fun u _ w _ huw => hq_avoid u w huw)]
      linarith [Real.pi_pos]
    · rw [q24 (D.inner_conv _ (List.get_mem _ _)) hqk]
  have hwi : q62 D.pos (D.inner.get i) q = 2 * Real.pi :=
    q28 (D.inner_cyc _ (List.get_mem _ _)).2.1
      (D.inner_conv _ (List.get_mem _ _)) hqi (fun u _ w _ huw => hq_avoid u w huw)
  have hwj : q62 D.pos (D.inner.get j) q = 2 * Real.pi :=
    q28 (D.inner_cyc _ (List.get_mem _ _)).2.1
      (D.inner_conv _ (List.get_mem _ _)) hqj (fun u _ w _ huw => hq_avoid u w huw)
  have hsum_ge : 4 * Real.pi ≤ ∑ k : Fin D.inner.length, q62 D.pos (D.inner.get k) q := by
    have hsub : ({i, j} : Finset (Fin D.inner.length)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hterm_nonneg k)
    rw [Finset.sum_pair hij, hwi, hwj] at hle
    linarith
  have hout_le : q62 D.pos D.outer q ≤ 2 * Real.pi := by
    by_cases hqo : q ∈ q105 D.pos D.outer
    · have hqo_open : q ∈ q29 D.pos D.outer := fun e he =>
        lt_of_le_of_ne (hqo e he) (hq_avoid e.1 e.2 (G.ne_of_adj (D.outer_cyc.2.2 e he))).symm
      rw [q28 D.outer_cyc.2.1 D.outer_conv hqo_open
        (fun u _ w _ huw => hq_avoid u w huw)]
    · rw [q24 D.outer_conv hqo]; linarith [Real.pi_pos]
  linarith [Real.pi_pos]
theorem q70 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    (i : Fin D.inner.length) :
    q29 D.pos (D.inner.get i) ⊆ q29 D.pos D.outer := by
  intro p hpi e he
  by_contra hle; push Not at hle
  let dx := (D.pos e.2).1 - (D.pos e.1).1
  let dy := (D.pos e.2).2 - (D.pos e.1).2
  have hlen : 0 < dx ^ 2 + dy ^ 2 := by
    have hne : D.pos e.1 ≠ D.pos e.2 := fun h => G.ne_of_adj (D.outer_cyc.2.2 e he) (D.pos_inj h)
    have h1 : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h; push Not at h
      exact hne (Prod.ext (by dsimp only [dx] at h; linarith) (by dsimp only [dy] at h; linarith))
    rcases h1 with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg dy)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg dx) (sq_pos_of_ne_zero hy)
  let ray : ℝ → Point := fun t => (p.1 + t * dy, p.2 - t * dx)
  have hray_cont : Continuous ray := by unfold ray; fun_prop
  have hray0 : ray 0 ∈ q29 D.pos (D.inner.get i) := by simpa [ray] using hpi
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp ((q76 D.pos _).preimage hray_cont) 0 hray0
  let p' := ray (δ / 2)
  have hp'_in : p' ∈ q29 D.pos (D.inner.get i) := by
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hp'_out : q6 (D.pos e.1) (D.pos e.2) p' < 0 := by
    have hcalc : q6 (D.pos e.1) (D.pos e.2) p' =
        q6 (D.pos e.1) (D.pos e.2) p - (δ / 2) * (dx ^ 2 + dy ^ 2) := by
      simp only [q6, p', ray, dx, dy]; ring
    nlinarith
  have hopen_out : IsOpen {q : Point | q6 (D.pos e.1) (D.pos e.2) q < 0} :=
    isOpen_lt (by unfold q6; fun_prop) continuous_const
  obtain ⟨q, ⟨hqi, hq_neg⟩, hq_avoid⟩ := q63 D.pos_inj
    ((q76 D.pos _).inter hopen_out) ⟨hp'_in, hp'_out⟩
  have hbal := q97 D hq_avoid
  have hterm_nonneg : ∀ k : Fin D.inner.length, 0 ≤ q62 D.pos (D.inner.get k) q := by
    intro k
    by_cases hqk : q ∈ q105 D.pos (D.inner.get k)
    · have hqk_open : q ∈ q29 D.pos (D.inner.get k) := fun f hf =>
        lt_of_le_of_ne (hqk f hf) (hq_avoid f.1 f.2 (G.ne_of_adj ((D.inner_cyc _ (List.get_mem _ _)).2.2 f hf))).symm
      rw [q28 (D.inner_cyc _ (List.get_mem _ _)).2.1
        (D.inner_conv _ (List.get_mem _ _)) hqk_open (fun u _ w _ huw => hq_avoid u w huw)]
      linarith [Real.pi_pos]
    · rw [q24 (D.inner_conv _ (List.get_mem _ _)) hqk]
  have hwi : q62 D.pos (D.inner.get i) q = 2 * Real.pi :=
    q28 (D.inner_cyc _ (List.get_mem _ _)).2.1
      (D.inner_conv _ (List.get_mem _ _)) hqi (fun u _ w _ huw => hq_avoid u w huw)
  have hsum_ge : 2 * Real.pi ≤ ∑ k : Fin D.inner.length, q62 D.pos (D.inner.get k) q := by
    have hle := Finset.single_le_sum (fun k _ => hterm_nonneg k) (Finset.mem_univ i)
    linarith
  have hout0 : q62 D.pos D.outer q = 0 :=
    q24 D.outer_conv (fun hm => by
      have h1 := hm e he
      change q6 (D.pos e.1) (D.pos e.2) q < 0 at hq_neg
      linarith)
  linarith [Real.pi_pos]
lemma q32 {n : ℕ} {G : SimpleGraph (Fin n)} {pos : Fin n → Point}
    {C : List (Fin n)} (hC : q60 G C) (hconv : q9 pos C)
    (_hpos : Function.Injective pos)
    {u v : Fin n} (huv : (u, v) ∈ q4 C) {p : Point} (hp : p ∈ q96 (pos u) (pos v)) :
    ∃ r > 0, ∀ q : Point, dist q p < r → 0 < q6 (pos u) (pos v) q → q ∈ q29 pos C := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
  have hm2 : 2 ≤ C.length := by have := hC.1; omega
  have huv_ne : u ≠ v := G.ne_of_adj (hC.2.2 (u, v) huv)
  have hpos_other : ∀ e ∈ q4 C, e ≠ (u, v) → 0 < q6 (pos e.1) (pos e.2) (segPt (pos u) (pos v) t) := by
    intro e he hne
    have huC : u ∈ C := by obtain ⟨k, rfl, _⟩ := (q7 hm2 u v).mp huv; exact List.get_mem C _
    have hvC : v ∈ C := by obtain ⟨k, _, rfl⟩ := (q7 hm2 u v).mp huv; exact List.get_mem C _
    have ho_u : 0 ≤ q6 (pos e.1) (pos e.2) (pos u) := by
      by_cases h1 : u = e.1; · rw [h1, q12]
      · by_cases h2 : u = e.2; · rw [h2, q13]
        · exact (hconv.2 e he u huC h1 h2).le
    have ho_v : 0 ≤ q6 (pos e.1) (pos e.2) (pos v) := by
      by_cases h1 : v = e.1; · rw [h1, q12]
      · by_cases h2 : v = e.2; · rw [h2, q13]
        · exact (hconv.2 e he v hvC h1 h2).le
    have hstrict : 0 < q6 (pos e.1) (pos e.2) (pos u) ∨ 0 < q6 (pos e.1) (pos e.2) (pos v) := by
      by_cases hu1 : u ≠ e.1 ∧ u ≠ e.2
      · exact Or.inl (hconv.2 e he u huC hu1.1 hu1.2)
      · by_cases hv1 : v ≠ e.1 ∧ v ≠ e.2
        · exact Or.inr (hconv.2 e he v hvC hv1.1 hv1.2)
        · exfalso
          push Not at hu1 hv1
          have hu_in : u = e.1 ∨ u = e.2 := by by_cases h : u = e.1; exact Or.inl h; exact Or.inr (hu1 h)
          have hv_in : v = e.1 ∨ v = e.2 := by by_cases h : v = e.1; exact Or.inl h; exact Or.inr (hv1 h)
          rcases hu_in with h1 | h1 <;> rcases hv_in with h2 | h2
          · exact huv_ne (h1.trans h2.symm)
          · exact hne (Prod.ext h1.symm h2.symm)
          · exact q49 hC huv (by rwa [h1, h2])
          · exact huv_ne (h1.trans h2.symm)
    rw [q18]
    rcases hstrict with h | h <;> nlinarith
  let U : Set Point := ⋂ e ∈ ((q4 C).toFinset.erase (u, v)), {q | 0 < q6 (pos e.1) (pos e.2) q}
  have hU_open : IsOpen U := isOpen_biInter_finset fun e _ =>
    isOpen_lt continuous_const (by unfold q6; fun_prop)
  have hpU : segPt (pos u) (pos v) t ∈ U := by
    simp only [U, Set.mem_iInter, Finset.mem_erase, List.mem_toFinset, Set.mem_ofPred_eq]
    intro e ⟨hne, he⟩; exact hpos_other e he hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open _ hpU
  refine ⟨r, hr_pos, fun q hq_dist hq_left e he => ?_⟩
  by_cases heq : e = (u, v)
  · rw [heq]; exact hq_left
  · have hqU := hr_sub hq_dist
    simp only [U, Set.mem_iInter, Finset.mem_erase, List.mem_toFinset, Set.mem_ofPred_eq] at hqU
    exact hqU e ⟨heq, he⟩
lemma q55 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    {u v : Fin n} (huv : G.Adj u v) :
    (∃ i : Fin D.inner.length, (u, v) ∈ q4 (D.inner.get i)) ∨
    (∃ i : Fin D.inner.length, (v, u) ∈ q4 (D.inner.get i)) := by
  by_cases h1 : (u, v) ∈ q4 D.outer
  · left
    have hcard := (D.edge_outer u v h1).2.1
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · by_cases h2 : (v, u) ∈ q4 D.outer
    · right
      have hcard := (D.edge_outer v u h2).2.1
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    · left
      have hcard := D.edge_inner u v huv h1 h2
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
theorem q25 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    {u v : Fin n} (huv : G.Adj u v) (j : Fin D.inner.length) :
    Disjoint (q96 (D.pos u) (D.pos v)) (q29 D.pos (D.inner.get j)) := by
  rw [Set.disjoint_left]
  intro p hp_seg hp_j
  have hface : ∃ (a b : Fin n) (i : Fin D.inner.length),
      G.Adj a b ∧ (a, b) ∈ q4 (D.inner.get i) ∧ p ∈ q96 (D.pos a) (D.pos b) := by
    rcases q55 D huv with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨u, v, i, huv, hi, hp_seg⟩
    · obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp_seg
      refine ⟨v, u, i, huv.symm, hi, ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩⟩
      ext <;> simp [segPt] <;> ring
  obtain ⟨a, b, i, hab, hab_in, hp_ab⟩ := hface
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨t, _, rfl⟩ := hp_ab
    have := hp_j (a, b) hab_in
    rw [q84] at this
    linarith
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := q32
    (D.inner_cyc _ (List.get_mem _ _)) (D.inner_conv _ (List.get_mem _ _)) D.pos_inj hab_in hp_ab
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp (q76 D.pos (D.inner.get j)) p hp_j
  let dx := (D.pos b).1 - (D.pos a).1
  let dy := (D.pos b).2 - (D.pos a).2
  have hlen : 0 < dx ^ 2 + dy ^ 2 := by
    have hne : D.pos a ≠ D.pos b := fun h => G.ne_of_adj hab (D.pos_inj h)
    have h1 : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h; push Not at h
      exact hne (Prod.ext (by dsimp only [dx] at h; linarith) (by dsimp only [dy] at h; linarith))
    rcases h1 with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg dy)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg dx) (sq_pos_of_ne_zero hy)
  let ray : ℝ → Point := fun s => (p.1 - s * dy, p.2 + s * dx)
  have hray_cont : Continuous ray := by unfold ray; fun_prop
  have hray0 : ray 0 ∈ Metric.ball p (min r₁ r₂) := by
    simp [ray, Metric.mem_ball, lt_min hr₁_pos hr₂_pos]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hray_cont) 0 hray0
  let q := ray (δ / 2)
  have hq_ball : dist q p < min r₁ r₂ := hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have hq_left : 0 < q6 (D.pos a) (D.pos b) q := by
    obtain ⟨t, _, hp_eq⟩ := hp_ab
    have hor0 : q6 (D.pos a) (D.pos b) p = 0 := by rw [← hp_eq, q84]
    have hcalc : q6 (D.pos a) (D.pos b) q =
        q6 (D.pos a) (D.pos b) p + (δ / 2) * (dx ^ 2 + dy ^ 2) := by
      simp only [q6, q, ray, dx, dy]; ring
    nlinarith
  have hqi : q ∈ q29 D.pos (D.inner.get i) := hr₁ q (lt_of_lt_of_le hq_ball (min_le_left _ _)) hq_left
  have hqj : q ∈ q29 D.pos (D.inner.get j) := hr₂ (lt_of_lt_of_le hq_ball (min_le_right _ _))
  exact Set.disjoint_left.mp (q38 D hij) hqi hqj
lemma q80 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    {w z : Fin n} (hwz : G.Adj w z) :
    ∃ (i : Fin D.inner.length), w ∈ D.inner.get i ∧
      ∀ (r : ℝ), 0 < r → ∀ (a b : Fin n), a ≠ b →
        ∃ q ∈ q29 D.pos (D.inner.get i), dist q (D.pos w) < r ∧ q6 (D.pos a) (D.pos b) q ≠ 0 := by
  have hi : ∃ i : Fin D.inner.length, w ∈ D.inner.get i := by
    rcases q55 D hwz with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hm2 : 2 ≤ (D.inner.get i).length := by have := (D.inner_cyc _ (List.get_mem _ i)).1; omega
      obtain ⟨k, rfl, _⟩ := (q7 hm2 w z).mp hi
      exact ⟨i, List.get_mem _ _⟩
    · have hm2 : 2 ≤ (D.inner.get i).length := by have := (D.inner_cyc _ (List.get_mem _ i)).1; omega
      obtain ⟨k, _, rfl⟩ := (q7 hm2 z w).mp hi
      exact ⟨i, List.get_mem _ _⟩
  obtain ⟨i, hwi⟩ := hi
  refine ⟨i, hwi, fun r hr a b hab => ?_⟩
  have hC := D.inner_cyc _ (List.get_mem _ i)
  have hconv := D.inner_conv _ (List.get_mem _ i)
  have hm3 := hC.1
  have hm2 : 2 ≤ (D.inner.get i).length := by omega
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hwi
  let F := D.inner.get i
  have hFlen : 3 ≤ F.length := hm3
  let v_next := F.get ⟨(k.val + 1) % F.length, Nat.mod_lt _ (by omega)⟩
  let v_prev := F.get ⟨(k.val + F.length - 1) % F.length, Nat.mod_lt _ (by omega)⟩
  have he1 : (w, v_next) ∈ q4 F := (q7 hm2 w v_next).mpr ⟨k, hk, rfl⟩
  have he2 : (v_prev, w) ∈ q4 F := (q7 hm2 v_prev w).mpr
    ⟨⟨(k.val + F.length - 1) % F.length, Nat.mod_lt _ (by omega)⟩, rfl, by
      rw [← hk]; congr 1; ext; dsimp only
      rw [Nat.mod_add_mod, show k.val + F.length - 1 + 1 = k.val + F.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]⟩
  let c : Point := (((D.pos v_prev).1 + (D.pos w).1 + (D.pos v_next).1) / 3,
    ((D.pos v_prev).2 + (D.pos w).2 + (D.pos v_next).2) / 3)
  have hvpF : v_prev ∈ F := List.get_mem _ _
  have hvnF : v_next ∈ F := List.get_mem _ _
  have hCinj := List.nodup_iff_injective_get.mp hC.2.1
  have hpn_ne : v_prev ≠ v_next := by
    intro h
    have hv := congr_arg Fin.val (hCinj h); dsimp only at hv
    have hklt : k.val < F.length := k.isLt
    by_cases h1 : k.val = 0
    · rw [h1] at hv; simp [Nat.mod_eq_of_lt (by omega : F.length - 1 < F.length),
        Nat.mod_eq_of_lt (by omega : 1 < F.length)] at hv; omega
    · have ha : (k.val + F.length - 1) % F.length = k.val - 1 := by
        have : k.val + F.length - 1 = (k.val - 1) + F.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha] at hv
      by_cases h2 : k.val + 1 < F.length
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · have : k.val + 1 = F.length := by omega
        rw [this, Nat.mod_self] at hv; omega
  have hwp_ne : w ≠ v_prev := G.ne_of_adj (hC.2.2 _ he2).symm
  have hwn_ne : w ≠ v_next := G.ne_of_adj (hC.2.2 _ he1)
  have hc_open : c ∈ q29 D.pos F := by
    intro e he
    have hor_c : q6 (D.pos e.1) (D.pos e.2) c =
        (q6 (D.pos e.1) (D.pos e.2) (D.pos v_prev) +
         q6 (D.pos e.1) (D.pos e.2) (D.pos w) +
         q6 (D.pos e.1) (D.pos e.2) (D.pos v_next)) / 3 := by
      simp only [q6, c]; ring
    rw [hor_c]
    have h1 : 0 ≤ q6 (D.pos e.1) (D.pos e.2) (D.pos v_prev) := by
      by_cases ha1 : v_prev = e.1; · rw [ha1, q12]
      · by_cases ha2 : v_prev = e.2; · rw [ha2, q13]
        · exact (hconv.2 e he v_prev hvpF ha1 ha2).le
    have h2 : 0 ≤ q6 (D.pos e.1) (D.pos e.2) (D.pos w) := by
      by_cases ha1 : w = e.1; · rw [ha1, q12]
      · by_cases ha2 : w = e.2; · rw [ha2, q13]
        · exact (hconv.2 e he w hwi ha1 ha2).le
    have h3 : 0 ≤ q6 (D.pos e.1) (D.pos e.2) (D.pos v_next) := by
      by_cases ha1 : v_next = e.1; · rw [ha1, q12]
      · by_cases ha2 : v_next = e.2; · rw [ha2, q13]
        · exact (hconv.2 e he v_next hvnF ha1 ha2).le
    have hstrict : 0 < q6 (D.pos e.1) (D.pos e.2) (D.pos v_prev) ∨
        0 < q6 (D.pos e.1) (D.pos e.2) (D.pos w) ∨
        0 < q6 (D.pos e.1) (D.pos e.2) (D.pos v_next) := by
      by_cases hp : v_prev ≠ e.1 ∧ v_prev ≠ e.2
      · exact Or.inl (hconv.2 e he v_prev hvpF hp.1 hp.2)
      · by_cases hw' : w ≠ e.1 ∧ w ≠ e.2
        · exact Or.inr (Or.inl (hconv.2 e he w hwi hw'.1 hw'.2))
        · by_cases hn : v_next ≠ e.1 ∧ v_next ≠ e.2
          · exact Or.inr (Or.inr (hconv.2 e he v_next hvnF hn.1 hn.2))
          · exfalso
            push Not at hp hw' hn
            have hp' : v_prev = e.1 ∨ v_prev = e.2 := by by_cases h : v_prev = e.1; exact Or.inl h; exact Or.inr (hp h)
            have hw'' : w = e.1 ∨ w = e.2 := by by_cases h : w = e.1; exact Or.inl h; exact Or.inr (hw' h)
            have hn' : v_next = e.1 ∨ v_next = e.2 := by by_cases h : v_next = e.1; exact Or.inl h; exact Or.inr (hn h)
            rcases hp' with h1 | h1 <;> rcases hw'' with h2 | h2 <;> rcases hn' with h3 | h3
            all_goals first
              | exact hwp_ne (h2.trans h1.symm)
              | exact hwn_ne (h2.trans h3.symm)
              | exact hpn_ne (h1.trans h3.symm)
    rcases hstrict with h | h | h <;> linarith
  have hcont : Continuous (segPt (D.pos w) c) := q92 _ _
  have h0 : segPt (D.pos w) c 0 ∈ Metric.ball (D.pos w) r := by simp [q85, hr]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hcont) 0 h0
  let s : ℝ := min (δ / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (by linarith) (by norm_num)
  have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hqs_ball : segPt (D.pos w) c s ∈ Metric.ball (D.pos w) r := by
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hqs_open : segPt (D.pos w) c s ∈ q29 D.pos F := by
    intro e he
    rw [q18]
    have hw_nn : 0 ≤ q6 (D.pos e.1) (D.pos e.2) (D.pos w) := by
      by_cases ha1 : w = e.1; · rw [ha1, q12]
      · by_cases ha2 : w = e.2; · rw [ha2, q13]
        · exact (hconv.2 e he w hwi ha1 ha2).le
    have hc_pos := hc_open e he
    nlinarith
  have hU_open : IsOpen (q29 D.pos F ∩ Metric.ball (D.pos w) r) :=
    (q76 D.pos F).inter Metric.isOpen_ball
  obtain ⟨q, ⟨hq_open, hq_ball⟩, hq_avoid⟩ :=
    q63 D.pos_inj hU_open ⟨hqs_open, hqs_ball⟩
  exact ⟨q, hq_open, hq_ball, hq_avoid a b hab⟩
theorem q124 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    {w z : Fin n} (hwz : G.Adj w z) (j : Fin D.inner.length) :
    D.pos w ∉ q29 D.pos (D.inner.get j) := by
  intro hw_in
  have hcont : Continuous (segPt (D.pos w) (D.pos z)) := q92 _ _
  have h0 : segPt (D.pos w) (D.pos z) 0 ∈ q29 D.pos (D.inner.get j) := by
    simpa [q85] using hw_in
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp ((q76 D.pos _).preimage hcont) 0 h0
  let t := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hmem_poly : segPt (D.pos w) (D.pos z) t ∈ q29 D.pos (D.inner.get j) := by
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact Set.disjoint_left.mp (q25 D hwz j) ⟨t, ⟨ht_pos, ht_lt1⟩, rfl⟩ hmem_poly
theorem q21 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    {u v w z : Fin n} (huv : G.Adj u v) (hwz : G.Adj w z) :
    D.pos w ∉ q96 (D.pos u) (D.pos v) := by
  intro hw_seg
  obtain ⟨t, ⟨ht0, ht1⟩, hweq⟩ := hw_seg
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hwu : w ≠ u := fun h => by
    subst h
    have := q157 (fun heq => huv_ne (D.pos_inj heq)) (hweq.trans (q85 _ _).symm)
    linarith
  have hwv : w ≠ v := fun h => by
    subst h
    have := q157 (fun heq => huv_ne (D.pos_inj heq)) (hweq.trans (q126 _ _).symm)
    linarith
  have hor0 : q6 (D.pos u) (D.pos v) (D.pos w) = 0 := by rw [← hweq, q84]
  obtain ⟨k, hwk, hk_near⟩ := q80 D hwz
  have hne_of_edge : ∀ (a b : Fin n) (i : Fin D.inner.length),
      (a, b) ∈ q4 (D.inner.get i) → q6 (D.pos a) (D.pos b) (D.pos w) = 0 →
      w ≠ a → w ≠ b → i ≠ k := by
    intro a b i hab hor hwa hwb heq
    subst heq
    have := (D.inner_conv _ (List.get_mem _ _)).2 (a, b) hab w hwk hwa hwb
    linarith
  by_cases h1 : (u, v) ∈ q4 D.outer
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [(D.edge_outer u v h1).2.1]; omega)
    have hi_in : (u, v) ∈ q4 (D.inner.get i) := (Finset.mem_filter.mp hi).2
    have hik : i ≠ k := hne_of_edge u v i hi_in hor0 hwu hwv
    obtain ⟨r, hr_pos, hr⟩ := q32
      (D.inner_cyc _ (List.get_mem _ _)) (D.inner_conv _ (List.get_mem _ _)) D.pos_inj hi_in ⟨t, ⟨ht0, ht1⟩, hweq⟩
    obtain ⟨q, hqk, hq_dist, hq_ne⟩ := hk_near r hr_pos u v huv_ne
    rcases lt_or_gt_of_ne hq_ne with hneg | hpos
    · have := q70 D k hqk (u, v) h1; linarith
    · exact Set.disjoint_left.mp (q38 D hik) (hr q hq_dist hpos) hqk
  · by_cases h2 : (v, u) ∈ q4 D.outer
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [(D.edge_outer v u h2).2.1]; omega)
      have hi_in : (v, u) ∈ q4 (D.inner.get i) := (Finset.mem_filter.mp hi).2
      have hor0' : q6 (D.pos v) (D.pos u) (D.pos w) = 0 := by rw [q57, hor0, neg_zero]
      have hik : i ≠ k := hne_of_edge v u i hi_in hor0' hwv hwu
      have hw_vu : D.pos w ∈ q96 (D.pos v) (D.pos u) :=
        ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [← hweq]; ext <;> simp [segPt] <;> ring⟩
      obtain ⟨r, hr_pos, hr⟩ := q32
        (D.inner_cyc _ (List.get_mem _ _)) (D.inner_conv _ (List.get_mem _ _)) D.pos_inj hi_in hw_vu
      obtain ⟨q, hqk, hq_dist, hq_ne⟩ := hk_near r hr_pos v u huv_ne.symm
      rcases lt_or_gt_of_ne hq_ne with hneg | hpos
      · have := q70 D k hqk (v, u) h2; linarith
      · exact Set.disjoint_left.mp (q38 D hik) (hr q hq_dist hpos) hqk
    ·
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by rw [D.edge_inner u v huv h1 h2]; omega)
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by rw [D.edge_inner v u huv.symm h2 h1]; omega)
      have hi₁_in : (u, v) ∈ q4 (D.inner.get i₁) := (Finset.mem_filter.mp hi₁).2
      have hi₂_in : (v, u) ∈ q4 (D.inner.get i₂) := (Finset.mem_filter.mp hi₂).2
      have hor0' : q6 (D.pos v) (D.pos u) (D.pos w) = 0 := by rw [q57, hor0, neg_zero]
      have hi₁k : i₁ ≠ k := hne_of_edge u v i₁ hi₁_in hor0 hwu hwv
      have hi₂k : i₂ ≠ k := hne_of_edge v u i₂ hi₂_in hor0' hwv hwu
      have hw_vu : D.pos w ∈ q96 (D.pos v) (D.pos u) :=
        ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [← hweq]; ext <;> simp [segPt] <;> ring⟩
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := q32
        (D.inner_cyc _ (List.get_mem _ _)) (D.inner_conv _ (List.get_mem _ _)) D.pos_inj hi₁_in ⟨t, ⟨ht0, ht1⟩, hweq⟩
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := q32
        (D.inner_cyc _ (List.get_mem _ _)) (D.inner_conv _ (List.get_mem _ _)) D.pos_inj hi₂_in hw_vu
      obtain ⟨q, hqk, hq_dist, hq_ne⟩ := hk_near (min r₁ r₂) (lt_min hr₁_pos hr₂_pos) u v huv_ne
      rcases lt_or_gt_of_ne hq_ne with hneg | hpos
      · have hpos' : 0 < q6 (D.pos v) (D.pos u) q := by rw [q57]; linarith
        exact Set.disjoint_left.mp (q38 D hi₂k)
          (hr₂ q (lt_of_lt_of_le hq_dist (min_le_right _ _)) hpos') hqk
      · exact Set.disjoint_left.mp (q38 D hi₁k)
          (hr₁ q (lt_of_lt_of_le hq_dist (min_le_left _ _)) hpos) hqk
lemma q61 {a b c : Point} (hab : a ≠ b) (hor : q6 a b c = 0) :
    ∃ s : ℝ, c = segPt a b s := by
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  have hlen : dx ^ 2 + dy ^ 2 ≠ 0 := by
    have h1 : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h; push Not at h
      exact hab (Prod.ext (by dsimp only [dx] at h; linarith) (by dsimp only [dy] at h; linarith))
    rcases h1 with hx | hy
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg dy)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg dx) (sq_pos_of_ne_zero hy)).ne'
  let s : ℝ := ((c.1 - a.1) * dx + (c.2 - a.2) * dy) / (dx ^ 2 + dy ^ 2)
  refine ⟨s, Prod.ext ?_ ?_⟩
  · simp only [segPt, s]
    field_simp [hlen]
    simp only [q6] at hor
    dsimp only [dx, dy]
    linear_combination -(b.2 - a.2) * hor
  · simp only [segPt, s]
    field_simp [hlen]
    simp only [q6] at hor
    dsimp only [dx, dy]
    linear_combination (b.1 - a.1) * hor
theorem q106 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    {e₁ e₂ : Edge G} (hne : e₁ ≠ e₂) :
    Disjoint (q96 (D.pos e₁.val.1) (D.pos e₁.val.2)) (q96 (D.pos e₂.val.1) (D.pos e₂.val.2)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  set u₁ := e₁.val.1; set v₁ := e₁.val.2
  set u₂ := e₂.val.1; set v₂ := e₂.val.2
  have he1 : G.Adj u₁ v₁ := e₁.2.2
  have he2 : G.Adj u₂ v₂ := e₂.2.2
  have h1ne : D.pos u₁ ≠ D.pos v₁ := fun h => G.ne_of_adj he1 (D.pos_inj h)
  have h2ne : D.pos u₂ ≠ D.pos v₂ := fun h => G.ne_of_adj he2 (D.pos_inj h)
  obtain ⟨τ₁, ⟨hτ10, hτ11⟩, hpeq1⟩ := hp1
  obtain ⟨τ₂, ⟨hτ20, hτ21⟩, hpeq2⟩ := hp2
  have horp : q6 (D.pos u₁) (D.pos v₁) p = 0 := by rw [← hpeq1, q84]
  by_cases hcol : q6 (D.pos u₁) (D.pos v₁) (D.pos u₂) = 0 ∧ q6 (D.pos u₁) (D.pos v₁) (D.pos v₂) = 0
  ·
    obtain ⟨s₂, hs₂⟩ := q61 h1ne hcol.1
    obtain ⟨t₂, ht₂⟩ := q61 h1ne hcol.2
    have hst_ne : s₂ ≠ t₂ := fun h => h2ne (hs₂.trans (h ▸ ht₂.symm))
    have hτeq : (1 - τ₂) * s₂ + τ₂ * t₂ = τ₁ := by
      have hp_eq : segPt (D.pos u₁) (D.pos v₁) ((1 - τ₂) * s₂ + τ₂ * t₂) = segPt (D.pos u₁) (D.pos v₁) τ₁ := by
        rw [hpeq1, ← hpeq2, hs₂, ht₂]
        ext <;> simp [segPt] <;> ring
      exact q157 h1ne hp_eq
    by_cases hs_in : 0 < s₂ ∧ s₂ < 1
    · exact q21 D he1 he2 ⟨s₂, hs_in, hs₂.symm⟩
    · by_cases ht_in : 0 < t₂ ∧ t₂ < 1
      · exact q21 D he1 he2.symm ⟨t₂, ht_in, ht₂.symm⟩
      ·
        have hnot01 : ¬ (s₂ = 0 ∧ t₂ = 1) := by
          rintro ⟨rfl, rfl⟩
          rw [q85] at hs₂; rw [q126] at ht₂
          exact hne (Subtype.ext (Prod.ext (D.pos_inj hs₂).symm (D.pos_inj ht₂).symm))
        have hnot10 : ¬ (s₂ = 1 ∧ t₂ = 0) := by
          rintro ⟨rfl, rfl⟩
          rw [q126] at hs₂; rw [q85] at ht₂
          have h1 := D.pos_inj hs₂; have h2 := D.pos_inj ht₂
          have := e₁.2.1; have := e₂.2.1; omega
        have hstraddle : (s₂ ≤ 0 ∧ 1 ≤ t₂) ∨ (t₂ ≤ 0 ∧ 1 ≤ s₂) := by
          rcases le_or_gt s₂ 0 with hs0 | hs0
          · rcases le_or_gt 1 t₂ with ht1 | ht1
            · exact Or.inl ⟨hs0, ht1⟩
            · have ht0 : t₂ ≤ 0 := by by_contra h; push Not at h; exact ht_in ⟨h, ht1⟩
              nlinarith
          · have hs1 : 1 ≤ s₂ := by by_contra h; push Not at h; exact hs_in ⟨hs0, h⟩
            rcases le_or_gt t₂ 0 with ht0 | ht0
            · exact Or.inr ⟨ht0, hs1⟩
            · have ht1 : 1 ≤ t₂ := by by_contra h; push Not at h; exact ht_in ⟨ht0, h⟩
              nlinarith
        rcases hstraddle with ⟨hs0, ht1⟩ | ⟨ht0, hs1⟩
        · have hcase : s₂ < 0 ∨ 1 < t₂ := by
            rcases eq_or_lt_of_le hs0 with rfl | hlt
            · rcases eq_or_lt_of_le ht1 with h1 | hgt
              · exact absurd ⟨rfl, h1.symm⟩ hnot01
              · exact Or.inr hgt
            · exact Or.inl hlt
          rcases hcase with hs_neg | ht_gt1
          ·
            refine q21 D he2 he1 ⟨-s₂ / (t₂ - s₂), ⟨div_pos (by linarith) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
            rw [hs₂, ht₂]; ext <;> simp only [segPt] <;> field_simp [show t₂ - s₂ ≠ 0 by linarith] <;> ring
          ·
            refine q21 D he2 he1.symm ⟨(1 - s₂) / (t₂ - s₂), ⟨div_pos (by linarith) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
            rw [hs₂, ht₂]; ext <;> simp only [segPt] <;> field_simp [show t₂ - s₂ ≠ 0 by linarith] <;> ring
        · have hcase : t₂ < 0 ∨ 1 < s₂ := by
            rcases eq_or_lt_of_le ht0 with rfl | hlt
            · rcases eq_or_lt_of_le hs1 with h1 | hgt
              · exact absurd ⟨h1.symm, rfl⟩ hnot10
              · exact Or.inr hgt
            · exact Or.inl hlt
          rcases hcase with ht_neg | hs_gt1
          ·
            refine q21 D he2 he1 ⟨s₂ / (s₂ - t₂), ⟨div_pos (by linarith) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
            rw [hs₂, ht₂]; ext <;> simp only [segPt] <;> field_simp [show s₂ - t₂ ≠ 0 by linarith] <;> ring
          ·
            refine q21 D he2 he1.symm ⟨(s₂ - 1) / (s₂ - t₂), ⟨div_pos (by linarith) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
            rw [hs₂, ht₂]; ext <;> simp only [segPt] <;> field_simp [show s₂ - t₂ ≠ 0 by linarith] <;> ring
  ·
    have hface : ∃ (a b : Fin n) (i : Fin D.inner.length),
        (a, b) ∈ q4 (D.inner.get i) ∧ p ∈ q96 (D.pos a) (D.pos b) ∧
        (q6 (D.pos a) (D.pos b) (D.pos u₂) ≠ 0 ∨ q6 (D.pos a) (D.pos b) (D.pos v₂) ≠ 0) := by
      rcases q55 D he1 with ⟨i, hi⟩ | ⟨i, hi⟩
      · refine ⟨u₁, v₁, i, hi, ⟨τ₁, ⟨hτ10, hτ11⟩, hpeq1⟩, ?_⟩
        by_contra h; push Not at h; exact hcol h
      · refine ⟨v₁, u₁, i, hi, ⟨1 - τ₁, ⟨by linarith, by linarith⟩, by rw [← hpeq1]; ext <;> simp [segPt] <;> ring⟩, ?_⟩
        by_contra h; push Not at h
        exact hcol ⟨by have h1 := h.1; rw [q57] at h1; linarith,
          by have h2 := h.2; rw [q57] at h2; linarith⟩
    obtain ⟨a, b, i, hab_in, hp_ab, hnoncol⟩ := hface
    have horp_ab : q6 (D.pos a) (D.pos b) p = 0 := by
      obtain ⟨s, _, hs⟩ := hp_ab; rw [← hs, q84]
    have hor_lin : (1 - τ₂) * q6 (D.pos a) (D.pos b) (D.pos u₂) +
        τ₂ * q6 (D.pos a) (D.pos b) (D.pos v₂) = 0 := by
      rw [← q18, hpeq2, horp_ab]
    have hslope_ne : q6 (D.pos a) (D.pos b) (D.pos v₂) - q6 (D.pos a) (D.pos b) (D.pos u₂) ≠ 0 := by
      intro h0
      have heq : q6 (D.pos a) (D.pos b) (D.pos v₂) = q6 (D.pos a) (D.pos b) (D.pos u₂) := by linarith
      rw [heq] at hor_lin
      have hu0 : q6 (D.pos a) (D.pos b) (D.pos u₂) = 0 := by nlinarith
      rcases hnoncol with h | h
      · exact h hu0
      · exact h (heq.trans hu0)
    obtain ⟨r, hr_pos, hr⟩ := q32
      (D.inner_cyc _ (List.get_mem _ _)) (D.inner_conv _ (List.get_mem _ _)) D.pos_inj hab_in hp_ab
    have hcont := q92 (D.pos u₂) (D.pos v₂)
    have hball0 : segPt (D.pos u₂) (D.pos v₂) τ₂ ∈ Metric.ball p r := by simp [hpeq2, hr_pos]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hcont) τ₂ hball0
    let eps := min (min (δ / 2) (τ₂ / 2)) ((1 - τ₂) / 2)
    have heps_pos : 0 < eps := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    let τ' := if 0 < q6 (D.pos a) (D.pos b) (D.pos v₂) - q6 (D.pos a) (D.pos b) (D.pos u₂)
      then τ₂ + eps else τ₂ - eps
    have hτ'_Ioo : τ' ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [τ']; split_ifs <;> constructor <;>
        linarith [min_le_right (δ / 2) (τ₂ / 2), min_le_left (min (δ / 2) (τ₂ / 2)) ((1 - τ₂) / 2),
          min_le_right (min (δ / 2) (τ₂ / 2)) ((1 - τ₂) / 2)]
    have hτ'_dist : dist (segPt (D.pos u₂) (D.pos v₂) τ') p < r := by
      apply hδ_sub
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp only [τ']; split_ifs
      · rw [add_sub_cancel_left, abs_of_pos heps_pos]
        exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
      · rw [show τ₂ - eps - τ₂ = -eps by ring, abs_neg, abs_of_pos heps_pos]
        exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
    have hτ'_pos : 0 < q6 (D.pos a) (D.pos b) (segPt (D.pos u₂) (D.pos v₂) τ') := by
      rw [q18]
      have hrewrite : ∀ s : ℝ, (1 - s) * q6 (D.pos a) (D.pos b) (D.pos u₂) +
          s * q6 (D.pos a) (D.pos b) (D.pos v₂) =
          (s - τ₂) * (q6 (D.pos a) (D.pos b) (D.pos v₂) - q6 (D.pos a) (D.pos b) (D.pos u₂)) := by
        intro s; linarith
      rw [hrewrite]
      dsimp only [τ']; split_ifs with hgt
      · have : τ₂ + eps - τ₂ = eps := by ring
        rw [this]; exact mul_pos heps_pos hgt
      · have hlt : q6 (D.pos a) (D.pos b) (D.pos v₂) - q6 (D.pos a) (D.pos b) (D.pos u₂) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hgt) hslope_ne
        have : τ₂ - eps - τ₂ = -eps := by ring
        rw [this]; nlinarith
    exact Set.disjoint_left.mp (q25 D he2 i)
      ⟨τ', hτ'_Ioo, rfl⟩ (hr _ hτ'_dist hτ'_pos)
theorem q23 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G)
    {w z : Fin n} (hwz : G.Adj w z) (hw_not : w ∉ D.outer) :
    D.pos w ∈ q29 D.pos D.outer := by
  obtain ⟨i, _, hi_near⟩ := q80 D hwz
  have hclosed : D.pos w ∈ q105 D.pos D.outer := by
    intro e he
    by_contra hneg; push Not at hneg
    have hopen : IsOpen {q : Point | q6 (D.pos e.1) (D.pos e.2) q < 0} :=
      isOpen_lt (by unfold q6; fun_prop) continuous_const
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (D.pos w) hneg
    obtain ⟨q, hqi, hq_dist, _⟩ := hi_near r hr_pos e.1 e.2 (G.ne_of_adj (D.outer_cyc.2.2 e he))
    have hq_neg : q6 (D.pos e.1) (D.pos e.2) q < 0 := hr_sub hq_dist
    have hq_pos : 0 < q6 (D.pos e.1) (D.pos e.2) q := q70 D i hqi e he
    linarith
  intro ⟨a, b⟩ hab
  refine lt_of_le_of_ne (hclosed (a, b) hab) ?_
  intro hor0
  have hor0' : q6 (D.pos a) (D.pos b) (D.pos w) = 0 := hor0.symm
  have hm3 := D.outer_cyc.1
  have hm2 : 2 ≤ D.outer.length := by omega
  obtain ⟨k, hka, hkb⟩ := (q7 hm2 a b).mp hab
  have ha_mem : a ∈ D.outer := hka ▸ List.get_mem _ _
  have hb_mem : b ∈ D.outer := hkb ▸ List.get_mem _ _
  have hwa : w ≠ a := fun h => hw_not (h ▸ ha_mem)
  have hwb : w ≠ b := fun h => hw_not (h ▸ hb_mem)
  have hab_adj : G.Adj a b := D.outer_cyc.2.2 (a, b) hab
  have hab_ne : D.pos a ≠ D.pos b := fun h => G.ne_of_adj hab_adj (D.pos_inj h)
  obtain ⟨t, ht_eq⟩ := q61 hab_ne hor0'
  have ht_ne0 : t ≠ 0 := fun h => hwa (D.pos_inj (ht_eq.trans (h ▸ q85 _ _)))
  have ht_ne1 : t ≠ 1 := fun h => hwb (D.pos_inj (ht_eq.trans (h ▸ q126 _ _)))
  let k_next : Fin D.outer.length := ⟨(k.val + 1) % D.outer.length, Nat.mod_lt _ (by omega)⟩
  let b_next := D.outer.get ⟨(k_next.val + 1) % D.outer.length, Nat.mod_lt _ (by omega)⟩
  let a_prev := D.outer.get ⟨(k.val + D.outer.length - 1) % D.outer.length, Nat.mod_lt _ (by omega)⟩
  have hbn_cyc : (b, b_next) ∈ q4 D.outer := (q7 hm2 b b_next).mpr ⟨k_next, hkb, rfl⟩
  have hap_cyc : (a_prev, a) ∈ q4 D.outer := (q7 hm2 a_prev a).mpr
    ⟨⟨(k.val + D.outer.length - 1) % D.outer.length, Nat.mod_lt _ (by omega)⟩, rfl, by
      rw [← hka]; congr 1; ext; dsimp only
      rw [Nat.mod_add_mod, show k.val + D.outer.length - 1 + 1 = k.val + D.outer.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]⟩
  have hCinj := List.nodup_iff_injective_get.mp D.outer_cyc.2.1
  have habn_ne : a ≠ b_next := by
    intro h
    have hidx : k = ⟨(k_next.val + 1) % D.outer.length, Nat.mod_lt _ (by omega)⟩ := hCinj (hka.trans h)
    have hval := congr_arg Fin.val hidx; dsimp only [k_next] at hval
    rw [Nat.mod_add_mod] at hval
    have hklt := k.isLt
    by_cases h1 : k.val + 2 < D.outer.length
    · rw [show k.val + 1 + 1 = k.val + 2 by omega, Nat.mod_eq_of_lt h1] at hval; omega
    · have h2 : k.val + 1 + 1 = (k.val + 2 - D.outer.length) + D.outer.length := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hbap_ne : b ≠ a_prev := by
    intro h
    have hidx : k_next = ⟨(k.val + D.outer.length - 1) % D.outer.length, Nat.mod_lt _ (by omega)⟩ := hCinj (hkb.trans h)
    have hval := congr_arg Fin.val hidx; dsimp only [k_next] at hval
    have hklt := k.isLt
    by_cases h1 : k.val = 0
    · rw [h1] at hval
      simp [Nat.mod_eq_of_lt (by omega : 1 < D.outer.length),
        Nat.mod_eq_of_lt (by omega : D.outer.length - 1 < D.outer.length)] at hval; omega
    · have h2 : (k.val + D.outer.length - 1) % D.outer.length = k.val - 1 := by
        have : k.val + D.outer.length - 1 = (k.val - 1) + D.outer.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hval
      by_cases h3 : k.val + 1 < D.outer.length
      · rw [Nat.mod_eq_of_lt h3] at hval; omega
      · have : k.val + 1 = D.outer.length := by omega
        rw [this, Nat.mod_self] at hval; omega
  have ho_bn : 0 < q6 (D.pos b) (D.pos b_next) (D.pos a) :=
    D.outer_conv.2 (b, b_next) hbn_cyc a ha_mem (G.ne_of_adj hab_adj) habn_ne
  have ho_ap : 0 < q6 (D.pos a_prev) (D.pos a) (D.pos b) :=
    D.outer_conv.2 (a_prev, a) hap_cyc b hb_mem hbap_ne (G.ne_of_adj hab_adj).symm
  have hle1 : 0 ≤ (1 - t) * q6 (D.pos b) (D.pos b_next) (D.pos a) := by
    have h1 := hclosed (b, b_next) hbn_cyc
    rw [ht_eq, q18, q12, mul_zero, add_zero] at h1
    exact h1
  have hge0 : 0 ≤ t * q6 (D.pos a_prev) (D.pos a) (D.pos b) := by
    have h1 := hclosed (a_prev, a) hap_cyc
    rw [ht_eq, q18, q13, mul_zero, zero_add] at h1
    exact h1
  have ht_pos : 0 < t := lt_of_le_of_ne (by nlinarith) ht_ne0.symm
  have ht_lt1 : t < 1 := lt_of_le_of_ne (by nlinarith) ht_ne1
  exact q21 D hab_adj hwz ⟨t, ⟨ht_pos, ht_lt1⟩, ht_eq.symm⟩
theorem q100 {G : SimpleGraph (Fin 4)} (h3 : q44 G) :
    Nonempty (q10 G) := by
  have hK4 : ∀ u v : Fin 4, u ≠ v → G.Adj u v := by
    intro u v huv
    have hdeg := q35 h3 u
    have hsub : Finset.univ.filter (fun w : Fin 4 => G.Adj u w) ⊆ Finset.univ.erase u := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm, Finset.mem_univ _⟩
    have hcard_erase : (Finset.univ.erase u : Finset (Fin 4)).card = 3 := by simp
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hv_mem : v ∈ Finset.univ.filter (fun w : Fin 4 => G.Adj u w) := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp hv_mem).2
  let pos : Fin 4 → Point
    | 0 => (0, 0)
    | 1 => (3, 0)
    | 2 => (0, 3)
    | 3 => (1, 1)
  have hpos_inj : Function.Injective pos := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [pos] at hij ⊢
  let outer : List (Fin 4) := [0, 1, 2]
  let inner : List (List (Fin 4)) := [[0, 1, 3], [1, 2, 3], [2, 0, 3]]
  have htri_cyc : ∀ a b c : Fin 4, a ≠ b → b ≠ c → c ≠ a → q60 G [a, b, c] := by
    intro a b c hab hbc hca
    refine ⟨by simp, by simp [hab, hbc, hca.symm], fun p hp => ?_⟩
    simp only [q4, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hK4 a b hab
    · exact hK4 b c hbc
    · exact hK4 c a hca
  have htri_conv : ∀ a b c : Fin 4, 0 < q6 (pos a) (pos b) (pos c) → q9 pos [a, b, c] := by
    intro a b c ho
    refine ⟨by simp, fun p hp w hw hw1 hw2 => ?_⟩
    simp only [q4, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hw1 | exact absurd rfl hw2
      | exact ho | (rw [← q36]; exact ho) | (rw [q36]; exact ho)
  have hcardE : Fintype.card (Edge G) = 6 := by
    have hbij : Fintype.card (Edge G) = Fintype.card {p : Fin 4 × Fin 4 // p.1 < p.2} := by
      refine Fintype.card_congr ⟨fun e => ⟨e.1, e.2.1⟩, fun p => ⟨p.1, p.2, hK4 _ _ p.2.ne⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [hbij]; decide
  have heuler : (outer :: inner).length = Module.finrank (ZMod 2) (q58 G) + 1 := by
    have hfr := q65 G
    have hcc := q52 (q82 h3)
    rw [hcardE, hcc] at hfr
    have : (outer :: inner).length = 4 := rfl
    omega
  have hcard_in : ∀ p : Fin 4 × Fin 4,
      (Finset.univ.filter fun i : Fin inner.length => p ∈ q4 (inner.get i)).card =
      (Finset.univ.filter fun i : Fin 3 => decide (p ∈ q4 (inner.get i)) = true).card := fun p => by
    congr 1; ext i; simp
  refine ⟨⟨pos, hpos_inj, outer, inner, htri_cyc 0 1 2 (by decide) (by decide) (by decide), ?_,
    htri_conv 0 1 2 (by simp [q6, pos]), ?_, ?_, ?_, heuler, ?_⟩⟩
  · intro F hF
    simp only [inner, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact htri_cyc 0 1 3 (by decide) (by decide) (by decide)
    · exact htri_cyc 1 2 3 (by decide) (by decide) (by decide)
    · exact htri_cyc 2 0 3 (by decide) (by decide) (by decide)
  · intro F hF
    simp only [inner, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact htri_conv 0 1 3 (by simp [q6, pos])
    · exact htri_conv 1 2 3 (by simp [q6, pos]; norm_num)
    · exact htri_conv 2 0 3 (by simp [q6, pos])
  · intro u v huv
    rw [hcard_in (u, v), hcard_in (v, u)]
    fin_cases u <;> fin_cases v
    all_goals
      first
      | (exfalso; revert huv; decide)
      | exact ⟨by decide, by decide, by decide⟩
  · intro u v huv h1 h2
    rw [hcard_in (u, v)]
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact absurd rfl (G.ne_of_adj huv)
      | (exfalso; apply h1; decide)
      | (exfalso; apply h2; decide)
      | decide
  ·
    have hadj0 : ∀ j : Fin (outer :: inner).length, q88 G (outer :: inner) ⟨0, by simp⟩ j := by
      intro j
      fin_cases j
      · exact ⟨q47 (hK4 0 1 (by decide)), by unfold q31 q47; simp [outer, q4],
          by unfold q31 q47; simp [outer, q4]⟩
      · exact ⟨q47 (hK4 0 1 (by decide)), by unfold q31 q47; simp [outer, q4],
          by unfold q31 q47; simp [inner, q4]⟩
      · exact ⟨q47 (hK4 1 2 (by decide)), by unfold q31 q47; simp [outer, q4],
          by unfold q31 q47; simp [inner, q4]⟩
      · exact ⟨q47 (hK4 0 2 (by decide)), by unfold q31 q47; simp [outer, q4],
          by unfold q31 q47; simp [inner, q4]⟩
    have hsym : ∀ a b, q88 G (outer :: inner) a b → q88 G (outer :: inner) b a :=
      fun _ _ ⟨e, h1, h2⟩ => ⟨e, h2, h1⟩
    intro i j
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hsym _ _ (hadj0 i)))
      (Relation.ReflTransGen.single (hadj0 j))
lemma q37 {n : ℕ} {G : SimpleGraph (Fin n)} {pos : Fin n → Point}
    {C : List (Fin n)} (hC : q60 G C) (hconv : q9 pos C) {v : Fin n} (hv : v ∈ C) :
    ∃ (r : List (Fin n)), 2 ≤ r.length ∧
      q60 G (v :: r) ∧ q9 pos (v :: r) ∧
      (∀ w, w ∈ v :: r ↔ w ∈ C) ∧
      (∀ p, p ∈ q4 (v :: r) ↔ p ∈ q4 C) := by
  have hm3 := hC.1
  have hm2 : 2 ≤ C.length := by omega
  have hm_pos : 0 < C.length := by omega
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hv
  let rot : List (Fin n) := (List.range C.length).map fun t => C.get ⟨(k.val + t) % C.length, Nat.mod_lt _ hm_pos⟩
  have hrot_len : rot.length = C.length := by simp [rot]
  have hrot_head : rot.head? = some v := by
    have h0 : rot[0]'(by omega) = v := by
      simp only [rot, List.getElem_map, List.getElem_range]
      have hidx : (⟨(k.val + 0) % C.length, Nat.mod_lt _ hm_pos⟩ : Fin C.length) = k :=
        Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
      rw [hidx, hk]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), h0]
  cases hrot_eq : rot with
  | nil => simp [hrot_eq] at hrot_head
  | cons v' r =>
    rw [hrot_eq] at hrot_head hrot_len
    simp only [List.head?_cons, Option.some.injEq] at hrot_head
    subst v'
    have hr_len : 2 ≤ r.length := by simp only [List.length_cons] at hrot_len; omega
    have hrot_get : ∀ i : Fin (v :: r).length,
        (v :: r).get i = C.get ⟨(k.val + i.val) % C.length, Nat.mod_lt _ hm_pos⟩ := by
      intro i
      have h1 : (v :: r).get i = rot.get ⟨i.val, by rw [hrot_eq]; exact i.isLt⟩ := by
        simp [hrot_eq]
      rw [h1]
      simp [rot, List.get_eq_getElem]
    have hmem_iff : ∀ w, w ∈ v :: r ↔ w ∈ C := by
      intro w; rw [← hrot_eq]
      simp only [rot, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨t, _, rfl⟩; exact List.get_mem C _
      · intro hw
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hw
        refine ⟨(j.val + C.length - k.val) % C.length, Nat.mod_lt _ hm_pos, ?_⟩
        congr 1; apply Fin.ext; dsimp only
        have hklt := k.isLt; have hjlt := j.isLt
        by_cases hle : k.val ≤ j.val
        · have h1 : (j.val + C.length - k.val) % C.length = j.val - k.val := by
            have : j.val + C.length - k.val = (j.val - k.val) + C.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show k.val + (j.val - k.val) = j.val by omega, Nat.mod_eq_of_lt hjlt]
        · have h1 : (j.val + C.length - k.val) % C.length = j.val + C.length - k.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1, show k.val + (j.val + C.length - k.val) = j.val + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
    have hnd : (v :: r).Nodup := by
      rw [← hrot_eq]
      refine List.nodup_range.map_on fun t₁ ht₁ t₂ ht₂ heq => ?_
      rw [List.mem_range] at ht₁ ht₂
      have hinj := congr_arg Fin.val (List.nodup_iff_injective_get.mp hC.2.1 heq)
      dsimp only at hinj
      have hklt := k.isLt
      by_cases h1 : k.val + t₁ < C.length <;> by_cases h2 : k.val + t₂ < C.length
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hinj; omega
      · have h2' : (k.val + t₂) % C.length = k.val + t₂ - C.length := by
          have : k.val + t₂ = (k.val + t₂ - C.length) + C.length := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt h1, h2'] at hinj; omega
      · have h1' : (k.val + t₁) % C.length = k.val + t₁ - C.length := by
          have : k.val + t₁ = (k.val + t₁ - C.length) + C.length := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1', Nat.mod_eq_of_lt h2] at hinj; omega
      · have h1' : (k.val + t₁) % C.length = k.val + t₁ - C.length := by
          have : k.val + t₁ = (k.val + t₁ - C.length) + C.length := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2' : (k.val + t₂) % C.length = k.val + t₂ - C.length := by
          have : k.val + t₂ = (k.val + t₂ - C.length) + C.length := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2'] at hinj; omega
    have hcyc_iff : ∀ p, p ∈ q4 (v :: r) ↔ p ∈ q4 C := by
      rintro ⟨u, w⟩
      rw [q7 (by omega), q7 hm2]
      constructor
      · rintro ⟨i, hi1, hi2⟩
        rw [hrot_get] at hi1 hi2
        refine ⟨⟨(k.val + i.val) % C.length, Nat.mod_lt _ hm_pos⟩, hi1, ?_⟩
        rw [← hi2]; congr 1; apply Fin.ext; dsimp only
        have hmod : (i.val + 1) % (v :: r).length = (i.val + 1) % C.length := congrArg ((i.val + 1) % ·) hrot_len
        rw [hmod, Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
      · rintro ⟨j, hj1, hj2⟩
        let t := (j.val + C.length - k.val) % C.length
        have ht_lt : t < (v :: r).length := by rw [hrot_len]; exact Nat.mod_lt _ hm_pos
        have hkt : (k.val + t) % C.length = j.val := by
          have hklt := k.isLt; have hjlt := j.isLt
          by_cases hle : k.val ≤ j.val
          · have h1 : t = j.val - k.val := by
              have : j.val + C.length - k.val = (j.val - k.val) + C.length := by omega
              dsimp only [t]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show k.val + (j.val - k.val) = j.val by omega, Nat.mod_eq_of_lt hjlt]
          · have h1 : t = j.val + C.length - k.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show k.val + (j.val + C.length - k.val) = j.val + C.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
        refine ⟨⟨t, ht_lt⟩, ?_, ?_⟩
        · rw [hrot_get]; dsimp only; rw [← hj1]; congr 1; exact Fin.ext hkt
        · rw [hrot_get]; dsimp only; rw [← hj2]; congr 1; apply Fin.ext; dsimp only
          rw [hrot_len, Nat.add_mod_mod, ← add_assoc, ← Nat.mod_add_mod, hkt]
    refine ⟨r, hr_len, ⟨by omega, hnd, fun p hp => hC.2.2 p ((hcyc_iff p).mp hp)⟩,
      ⟨by omega, fun p hp w hw hw1 hw2 => hconv.2 p ((hcyc_iff p).mp hp) w ((hmem_iff w).mp hw) hw1 hw2⟩,
      hmem_iff, hcyc_iff⟩
lemma q185 (v a b w d : Point) :
    q6 v a b * q6 v w (v.1 + d.1, v.2 + d.2) =
      q6 v a w * q6 v b (v.1 + d.1, v.2 + d.2) +
      q6 b v w * q6 v a (v.1 + d.1, v.2 + d.2) := by
  simp only [q6]; ring
lemma q164 (v d w : Point) (ε : ℝ) :
    q6 (v.1 + ε * d.1, v.2 + ε * d.2) v w = ε * q6 v w (v.1 + d.1, v.2 + d.2) := by
  simp only [q6]; ring
lemma q167 (b v d : Point) (ε : ℝ) :
    q6 b (v.1 + ε * d.1, v.2 + ε * d.2) v = ε * q6 v b (v.1 + d.1, v.2 + d.2) := by
  simp only [q6]; ring
lemma q132 (v a d : Point) (ε : ℝ) :
    q6 v a (v.1 + ε * d.1, v.2 + ε * d.2) = ε * q6 v a (v.1 + d.1, v.2 + d.2) := by
  simp only [q6]; ring
lemma q120 {n : ℕ} {pos : Fin n → Point}
    {v : Fin n} {r : List (Fin n)} (_hnd : (v :: r).Nodup) (hconv : q9 pos (v :: r))
    (d : Point) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      q9 (fun w => if w = v then ((pos v).1 + ε * d.1, (pos v).2 + ε * d.2) else pos w) (v :: r) := by
  let posε : ℝ → Fin n → Point := fun ε w => if w = v then ((pos v).1 + ε * d.1, (pos v).2 + ε * d.2) else pos w
  let S : Finset ((Fin n × Fin n) × Fin n) :=
    ((q4 (v :: r)).toFinset ×ˢ (v :: r).toFinset).filter fun x => x.2 ≠ x.1.1 ∧ x.2 ≠ x.1.2
  have hopen : IsOpen (⋂ x ∈ S, {ε : ℝ | 0 < q6 (posε ε x.1.1) (posε ε x.1.2) (posε ε x.2)}) := by
    refine isOpen_biInter_finset fun x _ => ?_
    refine isOpen_lt continuous_const ?_
    have hcont : ∀ u : Fin n, Continuous (fun ε : ℝ => posε ε u) := fun u => by
      dsimp only [posε]; split_ifs <;> fun_prop
    unfold q6
    exact ((continuous_fst.comp (hcont x.1.2)).sub (continuous_fst.comp (hcont x.1.1))).mul
      ((continuous_snd.comp (hcont x.2)).sub (continuous_snd.comp (hcont x.1.1))) |>.sub <|
      ((continuous_snd.comp (hcont x.1.2)).sub (continuous_snd.comp (hcont x.1.1))).mul
      ((continuous_fst.comp (hcont x.2)).sub (continuous_fst.comp (hcont x.1.1)))
  have h0_mem : (0 : ℝ) ∈ ⋂ x ∈ S, {ε : ℝ | 0 < q6 (posε ε x.1.1) (posε ε x.1.2) (posε ε x.2)} := by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
    rintro ⟨p, w⟩ ⟨⟨hp, hw⟩, hw1, hw2⟩
    have hpos0 : posε 0 = pos := by
      ext u <;> simp only [posε] <;> split_ifs with h <;> simp [h]
    rw [hpos0]
    exact hconv.2 p hp w hw hw1 hw2
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt => ⟨hconv.1, fun p hp w hw hw1 hw2 => ?_⟩⟩
  have hmem := hε₀_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt)
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hmem
  exact hmem (p, w) ⟨⟨hp, hw⟩, hw1, hw2⟩
lemma q8 {α : Type*} {x a b : α} {r : List α}
    (hr_h : r.head? = some a) (hr_l : r.getLast? = some b) :
    ∀ p : α × α, p ∈ q4 (x :: r) ↔
      p = (x, a) ∨ p = (b, x) ∨ p ∈ r.dropLast.zip r.tail := by
  cases r with
  | nil => simp at hr_h
  | cons a' t =>
    simp only [List.head?_cons, Option.some.injEq] at hr_h
    subst a'
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    have hlast_eq : (a :: t).getLast hne = b :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hr_l)
    have hzip_eq : ∀ (l : List α) (z : α) (hl : l ≠ []),
        ∀ q, q ∈ l.zip (l.tail ++ [z]) ↔
          q = (l.getLast hl, z) ∨ q ∈ l.dropLast.zip l.tail := by
      intro l z hl
      induction l with
      | nil => exact absurd rfl hl
      | cons c s ih =>
        cases s with
        | nil => intro q; simp
        | cons d u =>
          intro q
          simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons,
            List.dropLast_cons_of_ne_nil (List.cons_ne_nil d u), List.getLast_cons (List.cons_ne_nil d u)]
          have hih := ih (List.cons_ne_nil d u) q
          simp only [List.tail_cons] at hih
          rw [hih]
          tauto
    intro p
    simp only [q4, List.cons_append, List.zip_cons_cons, List.mem_cons, List.tail_cons]
    have h1 := hzip_eq (a :: t) x hne p
    simp only [List.tail_cons, hlast_eq] at h1
    rw [h1]
lemma q20 {α : Type*} {y x a b : α} {r : List α}
    (hr_h : r.head? = some a) (hr_l : r.getLast? = some b) :
    ∀ p : α × α, p ∈ q4 (y :: x :: r) ↔
      p = (y, x) ∨ p = (x, a) ∨ p = (b, y) ∨ p ∈ r.dropLast.zip r.tail := by
  cases r with
  | nil => simp at hr_h
  | cons a' t =>
    simp only [List.head?_cons, Option.some.injEq] at hr_h
    subst a'
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    have hlast_eq : (a :: t).getLast hne = b :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hr_l)
    have hzip_eq : ∀ (l : List α) (z : α) (hl : l ≠ []),
        ∀ q, q ∈ l.zip (l.tail ++ [z]) ↔
          q = (l.getLast hl, z) ∨ q ∈ l.dropLast.zip l.tail := by
      intro l z hl
      induction l with
      | nil => exact absurd rfl hl
      | cons c s ih =>
        cases s with
        | nil => intro q; simp
        | cons d u =>
          intro q
          simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons,
            List.dropLast_cons_of_ne_nil (List.cons_ne_nil d u), List.getLast_cons (List.cons_ne_nil d u)]
          have hih := ih (List.cons_ne_nil d u) q
          simp only [List.tail_cons] at hih
          rw [hih]
          tauto
    intro p
    simp only [q4, List.cons_append, List.zip_cons_cons, List.mem_cons, List.tail_cons]
    have h1 := hzip_eq (a :: t) y hne p
    simp only [List.tail_cons, hlast_eq] at h1
    rw [h1]
lemma q89 {n : ℕ} {pos : Fin (n + 1) → Point}
    {x y a b : Fin (n + 1)} {r : List (Fin (n + 1))}
    (hxy : x ≠ y) (hx_not_r : x ∉ r) (hy_not_r : y ∉ r) (hr_nd : r.Nodup)
    (hr_h : r.head? = some a) (hr_l : r.getLast? = some b)
    (hconv : q9 pos (x :: r))
    (d : Point)
    (hda : 0 < q6 (pos x) (pos a) ((pos x).1 + d.1, (pos x).2 + d.2))
    (hdb : 0 < q6 (pos x) (pos b) ((pos x).1 + d.1, (pos x).2 + d.2)) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      q9
        (fun w => if w = y then ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) else pos w)
        (y :: x :: r) := by
  have ha_mem : a ∈ r := List.mem_of_head? hr_h
  have hb_mem : b ∈ r := List.mem_of_getLast? hr_l
  have hab_ne : a ≠ b := by
    cases r with
    | nil => simp at hr_h
    | cons a' t =>
      have hlen3 := hconv.1
      cases t with
      | nil => simp at hlen3
      | cons c u =>
        simp only [List.head?_cons, Option.some.injEq] at hr_h; subst a'
        have hbt : b ∈ c :: u := by
          have hl : (c :: u).getLast? = some b := by simpa [List.getLast?_cons_cons] using hr_l
          exact List.mem_of_getLast? hl
        exact fun h => (List.nodup_cons.mp hr_nd).1 (h ▸ hbt)
  have hxa_cyc : (x, a) ∈ q4 (x :: r) := (q8 hr_h hr_l _).mpr (Or.inl rfl)
  have hbx_cyc : (b, x) ∈ q4 (x :: r) := (q8 hr_h hr_l _).mpr (Or.inr (Or.inl rfl))
  have hxa_ne : x ≠ a := fun h => hx_not_r (h ▸ ha_mem)
  have hxb_ne : x ≠ b := fun h => hx_not_r (h ▸ hb_mem)
  have hcone : ∀ w ∈ r, 0 < q6 (pos x) (pos w) ((pos x).1 + d.1, (pos x).2 + d.2) := by
    intro w hw
    have hAB : 0 < q6 (pos x) (pos a) (pos b) :=
      hconv.2 (x, a) hxa_cyc b (List.mem_cons_of_mem _ hb_mem) hxb_ne.symm hab_ne.symm
    have h1 : 0 ≤ q6 (pos x) (pos a) (pos w) := by
      by_cases hwa : w = a; · rw [hwa, q13]
      · exact (hconv.2 (x, a) hxa_cyc w (List.mem_cons_of_mem _ hw) (fun h => hx_not_r (by change w = x at h; rw [← h]; exact hw)) hwa).le
    have h2 : 0 ≤ q6 (pos b) (pos x) (pos w) := by
      by_cases hwb : w = b; · rw [hwb, q12]
      · exact (hconv.2 (b, x) hbx_cyc w (List.mem_cons_of_mem _ hw) hwb (fun h => hx_not_r (by change w = x at h; rw [← h]; exact hw))).le
    have hstrict : 0 < q6 (pos x) (pos a) (pos w) ∨ 0 < q6 (pos b) (pos x) (pos w) := by
      by_cases hwa : w = a
      · right; rw [hwa]; exact hconv.2 (b, x) hbx_cyc a (List.mem_cons_of_mem _ ha_mem) hab_ne hxa_ne.symm
      · left; exact hconv.2 (x, a) hxa_cyc w (List.mem_cons_of_mem _ hw) (fun h => hx_not_r (by change w = x at h; rw [← h]; exact hw)) hwa
    have hpl := q185 (pos x) (pos a) (pos b) (pos w) d
    rcases hstrict with h | h <;> nlinarith
  let posε : ℝ → Fin (n + 1) → Point := fun ε w => if w = y then ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) else pos w
  have hcont_orient : ∀ (u₁ u₂ u₃ : Fin (n + 1)),
      Continuous (fun ε : ℝ => q6 (posε ε u₁) (posε ε u₂) (posε ε u₃)) := by
    intro u₁ u₂ u₃
    have hc : ∀ u, Continuous (fun ε : ℝ => posε ε u) := fun u => by dsimp only [posε]; split_ifs <;> fun_prop
    unfold q6
    exact ((continuous_fst.comp (hc u₂)).sub (continuous_fst.comp (hc u₁))).mul
      ((continuous_snd.comp (hc u₃)).sub (continuous_snd.comp (hc u₁))) |>.sub <|
      ((continuous_snd.comp (hc u₂)).sub (continuous_snd.comp (hc u₁))).mul
      ((continuous_fst.comp (hc u₃)).sub (continuous_fst.comp (hc u₁)))
  let S₁ : Finset (Fin (n + 1)) := r.toFinset.erase b
  let S₂ : Finset (Fin (n + 1) × Fin (n + 1)) := (r.dropLast.zip r.tail).toFinset
  let U : Set ℝ :=
    (⋂ w ∈ S₁, {ε : ℝ | 0 < q6 (posε ε b) (posε ε y) (posε ε w)}) ∩
    (⋂ p ∈ S₂, {ε : ℝ | 0 < q6 (posε ε p.1) (posε ε p.2) (posε ε y)})
  have hU_open : IsOpen U :=
    (isOpen_biInter_finset fun _ _ => isOpen_lt continuous_const (hcont_orient _ _ _)).inter
    (isOpen_biInter_finset fun _ _ => isOpen_lt continuous_const (hcont_orient _ _ _))
  have h0_U : (0 : ℝ) ∈ U := by
    constructor
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, S₁, Finset.mem_erase, List.mem_toFinset]
      intro w ⟨hwb, hwr⟩
      have hwy : w ≠ y := fun h => hy_not_r (h ▸ hwr)
      have hby : b ≠ y := fun h => hy_not_r (h ▸ hb_mem)
      simp only [posε, if_neg hby, if_pos rfl, if_neg hwy, zero_mul, add_zero]
      exact hconv.2 (b, x) hbx_cyc w (List.mem_cons_of_mem _ hwr) hwb (fun h => hx_not_r (by change w = x at h; rw [← h]; exact hwr))
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, S₂, List.mem_toFinset]
      intro p hp
      have hp_mem := List.of_mem_zip hp
      have hp1_r : p.1 ∈ r := List.dropLast_subset _ hp_mem.1
      have hp2_r : p.2 ∈ r := List.mem_of_mem_tail hp_mem.2
      have hp1y : p.1 ≠ y := fun h => hy_not_r (h ▸ hp1_r)
      have hp2y : p.2 ≠ y := fun h => hy_not_r (h ▸ hp2_r)
      have hp1x : x ≠ p.1 := fun h => hx_not_r (h ▸ hp1_r)
      have hp2x : x ≠ p.2 := fun h => hx_not_r (h ▸ hp2_r)
      simp only [posε, if_neg hp1y, if_neg hp2y, if_pos rfl, zero_mul, add_zero]
      exact hconv.2 p ((q8 hr_h hr_l p).mpr (Or.inr (Or.inr hp))) x List.mem_cons_self hp1x hp2x
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt => ⟨by have := hconv.1; simp at this ⊢; omega, fun p hp w hw hw1 hw2 => ?_⟩⟩
  have hεU := hε₀_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt)
  rw [q20 hr_h hr_l] at hp
  rcases hp with rfl | rfl | rfl | hp_mid
  ·
    have hwr : w ∈ r := by
      rcases List.mem_cons.mp hw with hwy' | h1
      · exact absurd hwy' hw1
      · rcases List.mem_cons.mp h1 with hwx' | h2
        · exact absurd hwx' hw2
        · exact h2
    have hwy : w ≠ y := fun h => hy_not_r (h ▸ hwr)
    simp only [↓reduceIte, if_neg hxy, if_neg hwy]
    rw [q164]
    exact mul_pos hε_pos (hcone w hwr)
  ·
    have hay : a ≠ y := fun h => hy_not_r (h ▸ ha_mem)
    rcases List.mem_cons.mp hw with hwy' | h1
    · rw [hwy']; simp only [if_neg hxy, if_neg hay, ↓reduceIte]
      rw [q132]; exact mul_pos hε_pos hda
    · rcases List.mem_cons.mp h1 with hwx' | hwr
      · exact absurd hwx' hw1
      · have hwy : w ≠ y := fun h => hy_not_r (h ▸ hwr)
        simp only [if_neg hxy, if_neg hay, if_neg hwy]
        exact hconv.2 (x, a) hxa_cyc w (List.mem_cons_of_mem _ hwr) hw1 hw2
  ·
    have hby : b ≠ y := fun h => hy_not_r (h ▸ hb_mem)
    rcases List.mem_cons.mp hw with hwy' | h1
    · exact absurd hwy' hw2
    · rcases List.mem_cons.mp h1 with hwx' | hwr
      · rw [hwx']; simp only [if_neg hby, ↓reduceIte, if_neg hxy]
        rw [q167]; exact mul_pos hε_pos hdb
      · have h1U := hεU.1
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, S₁, Finset.mem_erase, List.mem_toFinset] at h1U
        exact h1U w ⟨hw1, hwr⟩
  ·
    have hp_mem := List.of_mem_zip hp_mid
    have hp1_r : p.1 ∈ r := List.dropLast_subset _ hp_mem.1
    have hp2_r : p.2 ∈ r := List.mem_of_mem_tail hp_mem.2
    have hp1y : p.1 ≠ y := fun h => hy_not_r (h ▸ hp1_r)
    have hp2y : p.2 ≠ y := fun h => hy_not_r (h ▸ hp2_r)
    rcases List.mem_cons.mp hw with hwy' | h1
    · rw [hwy']
      have h2U := hεU.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, S₂, List.mem_toFinset] at h2U
      exact h2U p hp_mid
    · rcases List.mem_cons.mp h1 with hwx' | hwr
      · rw [hwx']; simp only [if_neg hp1y, if_neg hp2y, if_neg hxy]
        rw [hwx'] at hw1 hw2
        exact hconv.2 p ((q8 hr_h hr_l p).mpr (Or.inr (Or.inr hp_mid))) x List.mem_cons_self hw1 hw2
      · have hwy : w ≠ y := fun h => hy_not_r (h ▸ hwr)
        simp only [if_neg hp1y, if_neg hp2y, if_neg hwy]
        exact hconv.2 p ((q8 hr_h hr_l p).mpr (Or.inr (Or.inr hp_mid))) w
          (List.mem_cons_of_mem _ hwr) hw1 hw2
lemma q27 {α : Type*} {x y a b : α} {r : List α}
    (hr_h : r.head? = some a) (hr_l : r.getLast? = some b) :
    ∀ p : α × α, p ∈ q4 (x :: y :: r) ↔
      p = (x, y) ∨ p = (y, a) ∨ p = (b, x) ∨ p ∈ r.dropLast.zip r.tail :=
  q20 hr_h hr_l
lemma q79 {n : ℕ} {pos : Fin (n + 1) → Point}
    {x y a b : Fin (n + 1)} {r : List (Fin (n + 1))}
    (hxy : x ≠ y) (hx_not_r : x ∉ r) (hy_not_r : y ∉ r) (hr_nd : r.Nodup)
    (hr_h : r.head? = some a) (hr_l : r.getLast? = some b)
    (hconv : q9 pos (x :: r))
    (d : Point)
    (hda : 0 < q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos a))
    (hdb : 0 < q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos b)) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      q9
        (fun w => if w = y then ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) else pos w)
        (x :: y :: r) := by
  have ha_mem : a ∈ r := List.mem_of_head? hr_h
  have hb_mem : b ∈ r := List.mem_of_getLast? hr_l
  have hab_ne : a ≠ b := by
    cases r with
    | nil => simp at hr_h
    | cons a' t =>
      have hlen3 := hconv.1
      cases t with
      | nil => simp at hlen3
      | cons c u =>
        simp only [List.head?_cons, Option.some.injEq] at hr_h; subst a'
        have hbt : b ∈ c :: u := by
          have hl : (c :: u).getLast? = some b := by simpa [List.getLast?_cons_cons] using hr_l
          exact List.mem_of_getLast? hl
        exact fun h => (List.nodup_cons.mp hr_nd).1 (h ▸ hbt)
  have hxa_cyc : (x, a) ∈ q4 (x :: r) := (q8 hr_h hr_l _).mpr (Or.inl rfl)
  have hbx_cyc : (b, x) ∈ q4 (x :: r) := (q8 hr_h hr_l _).mpr (Or.inr (Or.inl rfl))
  have hxa_ne : x ≠ a := fun h => hx_not_r (h ▸ ha_mem)
  have hxb_ne : x ≠ b := fun h => hx_not_r (h ▸ hb_mem)
  have hcone : ∀ w ∈ r, 0 < q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos w) := by
    intro w hw
    have hAB : 0 < q6 (pos x) (pos a) (pos b) :=
      hconv.2 (x, a) hxa_cyc b (List.mem_cons_of_mem _ hb_mem) hxb_ne.symm hab_ne.symm
    have h1 : 0 ≤ q6 (pos x) (pos a) (pos w) := by
      by_cases hwa : w = a; · rw [hwa, q13]
      · exact (hconv.2 (x, a) hxa_cyc w (List.mem_cons_of_mem _ hw) (fun h => hx_not_r (by change w = x at h; rw [← h]; exact hw)) hwa).le
    have h2 : 0 ≤ q6 (pos b) (pos x) (pos w) := by
      by_cases hwb : w = b; · rw [hwb, q12]
      · exact (hconv.2 (b, x) hbx_cyc w (List.mem_cons_of_mem _ hw) hwb (fun h => hx_not_r (by change w = x at h; rw [← h]; exact hw))).le
    have hstrict : 0 < q6 (pos x) (pos a) (pos w) ∨ 0 < q6 (pos b) (pos x) (pos w) := by
      by_cases hwa : w = a
      · right; rw [hwa]; exact hconv.2 (b, x) hbx_cyc a (List.mem_cons_of_mem _ ha_mem) hab_ne hxa_ne.symm
      · left; exact hconv.2 (x, a) hxa_cyc w (List.mem_cons_of_mem _ hw) (fun h => hx_not_r (by change w = x at h; rw [← h]; exact hw)) hwa
    have hpl : q6 (pos x) (pos a) (pos b) * q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos w) =
        q6 (pos x) (pos a) (pos w) * q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos b) +
        q6 (pos b) (pos x) (pos w) * q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos a) := by
      simp only [q6]; ring
    rcases hstrict with h | h <;> nlinarith
  let posε : ℝ → Fin (n + 1) → Point := fun ε w => if w = y then ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) else pos w
  have hcont_orient : ∀ (u₁ u₂ u₃ : Fin (n + 1)),
      Continuous (fun ε : ℝ => q6 (posε ε u₁) (posε ε u₂) (posε ε u₃)) := by
    intro u₁ u₂ u₃
    have hc : ∀ u, Continuous (fun ε : ℝ => posε ε u) := fun u => by dsimp only [posε]; split_ifs <;> fun_prop
    unfold q6
    exact ((continuous_fst.comp (hc u₂)).sub (continuous_fst.comp (hc u₁))).mul
      ((continuous_snd.comp (hc u₃)).sub (continuous_snd.comp (hc u₁))) |>.sub <|
      ((continuous_snd.comp (hc u₂)).sub (continuous_snd.comp (hc u₁))).mul
      ((continuous_fst.comp (hc u₃)).sub (continuous_fst.comp (hc u₁)))
  let S₁ : Finset (Fin (n + 1)) := r.toFinset.erase a
  let S₂ : Finset (Fin (n + 1) × Fin (n + 1)) := (r.dropLast.zip r.tail).toFinset
  let U : Set ℝ :=
    (⋂ w ∈ S₁, {ε : ℝ | 0 < q6 (posε ε y) (posε ε a) (posε ε w)}) ∩
    (⋂ p ∈ S₂, {ε : ℝ | 0 < q6 (posε ε p.1) (posε ε p.2) (posε ε y)})
  have hU_open : IsOpen U :=
    (isOpen_biInter_finset fun _ _ => isOpen_lt continuous_const (hcont_orient _ _ _)).inter
    (isOpen_biInter_finset fun _ _ => isOpen_lt continuous_const (hcont_orient _ _ _))
  have h0_U : (0 : ℝ) ∈ U := by
    constructor
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, S₁, Finset.mem_erase, List.mem_toFinset]
      intro w ⟨hwa, hwr⟩
      have hwy : w ≠ y := fun h => hy_not_r (h ▸ hwr)
      have hay : a ≠ y := fun h => hy_not_r (h ▸ ha_mem)
      simp only [posε, if_pos rfl, if_neg hay, if_neg hwy, zero_mul, add_zero]
      exact hconv.2 (x, a) hxa_cyc w (List.mem_cons_of_mem _ hwr) (fun h => hx_not_r (by change w = x at h; rw [← h]; exact hwr)) hwa
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq, S₂, List.mem_toFinset]
      intro p hp
      have hp_mem := List.of_mem_zip hp
      have hp1_r : p.1 ∈ r := List.dropLast_subset _ hp_mem.1
      have hp2_r : p.2 ∈ r := List.mem_of_mem_tail hp_mem.2
      have hp1y : p.1 ≠ y := fun h => hy_not_r (h ▸ hp1_r)
      have hp2y : p.2 ≠ y := fun h => hy_not_r (h ▸ hp2_r)
      have hp1x : x ≠ p.1 := fun h => hx_not_r (h ▸ hp1_r)
      have hp2x : x ≠ p.2 := fun h => hx_not_r (h ▸ hp2_r)
      simp only [posε, if_neg hp1y, if_neg hp2y, if_pos rfl, zero_mul, add_zero]
      exact hconv.2 p ((q8 hr_h hr_l p).mpr (Or.inr (Or.inr hp))) x List.mem_cons_self hp1x hp2x
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt => ⟨by have := hconv.1; simp at this ⊢; omega, fun p hp w hw hw1 hw2 => ?_⟩⟩
  have hεU := hε₀_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt)
  rw [q27 hr_h hr_l] at hp
  rcases hp with rfl | rfl | rfl | hp_mid
  ·
    have hwr : w ∈ r := by
      rcases List.mem_cons.mp hw with hwx' | h1
      · exact absurd hwx' hw1
      · rcases List.mem_cons.mp h1 with hwy' | h2
        · exact absurd hwy' hw2
        · exact h2
    have hwy : w ≠ y := fun h => hy_not_r (h ▸ hwr)
    simp only [if_neg hxy, ↓reduceIte, if_neg hwy]
    have hscale : q6 (pos x) ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) (pos w) =
        ε * q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos w) := by simp only [q6]; ring
    rw [hscale]; exact mul_pos hε_pos (hcone w hwr)
  ·
    have hay : a ≠ y := fun h => hy_not_r (h ▸ ha_mem)
    rcases List.mem_cons.mp hw with hwx' | h1
    · rw [hwx']; simp only [↓reduceIte, if_neg hay, if_neg hxy]
      have hscale : q6 ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) (pos a) (pos x) =
          ε * q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos a) := by simp only [q6]; ring
      rw [hscale]; exact mul_pos hε_pos hda
    · rcases List.mem_cons.mp h1 with hwy' | hwr
      · exact absurd hwy' hw1
      · have h1U := hεU.1
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, S₁, Finset.mem_erase, List.mem_toFinset] at h1U
        exact h1U w ⟨hw2, hwr⟩
  ·
    have hby : b ≠ y := fun h => hy_not_r (h ▸ hb_mem)
    rcases List.mem_cons.mp hw with hwx' | h1
    · exact absurd hwx' hw2
    · rcases List.mem_cons.mp h1 with hwy' | hwr
      · rw [hwy']; simp only [if_neg hby, if_neg hxy, ↓reduceIte]
        have hscale : q6 (pos b) (pos x) ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) =
            ε * q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos b) := by simp only [q6]; ring
        rw [hscale]; exact mul_pos hε_pos hdb
      · have hwy : w ≠ y := fun h => hy_not_r (h ▸ hwr)
        simp only [if_neg hby, if_neg hxy, if_neg hwy]
        exact hconv.2 (b, x) hbx_cyc w (List.mem_cons_of_mem _ hwr) hw1 hw2
  ·
    have hp_mem := List.of_mem_zip hp_mid
    have hp1_r : p.1 ∈ r := List.dropLast_subset _ hp_mem.1
    have hp2_r : p.2 ∈ r := List.mem_of_mem_tail hp_mem.2
    have hp1y : p.1 ≠ y := fun h => hy_not_r (h ▸ hp1_r)
    have hp2y : p.2 ≠ y := fun h => hy_not_r (h ▸ hp2_r)
    rcases List.mem_cons.mp hw with hwx' | h1
    · rw [hwx']; simp only [if_neg hp1y, if_neg hp2y, if_neg hxy]
      rw [hwx'] at hw1 hw2
      exact hconv.2 p ((q8 hr_h hr_l p).mpr (Or.inr (Or.inr hp_mid))) x List.mem_cons_self hw1 hw2
    · rcases List.mem_cons.mp h1 with hwy' | hwr
      · rw [hwy']
        have h2U := hεU.2
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, S₂, List.mem_toFinset] at h2U
        exact h2U p hp_mid
      · have hwy : w ≠ y := fun h => hy_not_r (h ▸ hwr)
        simp only [if_neg hp1y, if_neg hp2y, if_neg hwy]
        exact hconv.2 p ((q8 hr_h hr_l p).mpr (Or.inr (Or.inr hp_mid))) w
          (List.mem_cons_of_mem _ hwr) hw1 hw2
lemma q146 {n : ℕ} {pos : Fin (n + 1) → Point}
    {x y a : Fin (n + 1)} (hxy : x ≠ y) (hay : a ≠ y)
    (d : Point) (hda : 0 < q6 (pos x) (pos a) ((pos x).1 + d.1, (pos x).2 + d.2))
    {ε : ℝ} (hε : 0 < ε) :
    q9 (fun w => if w = y then ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) else pos w) [x, a, y] := by
  have ho : 0 < q6 (pos x) (pos a) ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) := by
    rw [q132]; exact mul_pos hε hda
  refine ⟨by simp, fun p hp w hw hw1 hw2 => ?_⟩
  simp only [q4, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hw1
    | exact absurd rfl hw2
    | (simp only [if_neg hxy, if_neg hay, ↓reduceIte];
       first | exact ho | (rw [← q36]; exact ho) | (rw [q36]; exact ho))
lemma q147 {n : ℕ} {pos : Fin (n + 1) → Point}
    {x y b : Fin (n + 1)} (hxy : x ≠ y) (hby : b ≠ y)
    (d : Point) (hdb : 0 < q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos b))
    {ε : ℝ} (hε : 0 < ε) :
    q9 (fun w => if w = y then ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) else pos w) [x, y, b] := by
  have ho : 0 < q6 (pos x) ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) (pos b) := by
    have : q6 (pos x) ((pos x).1 + ε * d.1, (pos x).2 + ε * d.2) (pos b) =
        ε * q6 (pos x) ((pos x).1 + d.1, (pos x).2 + d.2) (pos b) := by simp only [q6]; ring
    rw [this]; exact mul_pos hε hdb
  refine ⟨by simp, fun p hp w hw hw1 hw2 => ?_⟩
  simp only [q4, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hw1
    | exact absurd rfl hw2
    | (simp only [if_neg hxy, if_neg hby, ↓reduceIte];
       first | exact ho | (rw [← q36]; exact ho) | (rw [q36]; exact ho))
lemma q160 (v u : Point) (dir₀ : ℂ) (r θ φ : ℝ)
    (hu : toC u - toC v = (r : ℂ) * dir₀ * Complex.exp ((θ : ℂ) * Complex.I)) :
    let dC : ℂ := dir₀ * Complex.exp ((φ : ℂ) * Complex.I)
    q6 v (v.1 + dC.re, v.2 + dC.im) u = r * ‖dir₀‖ ^ 2 * Real.sin (θ - φ) := by
  intro dC
  have hor_im : ∀ c : ℂ, q6 v (v.1 + c.re, v.2 + c.im) u = (starRingEnd ℂ c * (toC u - toC v)).im := fun c => by
    have hsub : toC u - toC v = ⟨u.1 - v.1, u.2 - v.2⟩ := by apply Complex.ext <;> simp [toC]
    rw [hsub, Complex.mul_im]
    simp only [q6, Complex.conj_re, Complex.conj_im]
    ring
  rw [hor_im dC, hu]
  have hconj : starRingEnd ℂ dC = starRingEnd ℂ dir₀ * Complex.exp ((-(φ : ℂ)) * Complex.I) := by
    dsimp only [dC]
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; ring
  rw [hconj]
  have hprod : starRingEnd ℂ dir₀ * Complex.exp ((-(φ : ℂ)) * Complex.I) *
      ((r : ℂ) * dir₀ * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((r * ‖dir₀‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) := by
    have hnorm : starRingEnd ℂ dir₀ * dir₀ = ((‖dir₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hexp : Complex.exp ((-(φ : ℂ)) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc starRingEnd ℂ dir₀ * Complex.exp ((-(φ : ℂ)) * Complex.I) *
          ((r : ℂ) * dir₀ * Complex.exp ((θ : ℂ) * Complex.I))
        = (r : ℂ) * (starRingEnd ℂ dir₀ * dir₀) *
          (Complex.exp ((-(φ : ℂ)) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
      _ = ((r * ‖dir₀‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) := by
          rw [hnorm, hexp]; push_cast; ring
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
lemma q95 {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ < θ₃) (h34 : θ₃ ≤ θ₄) (h4 : θ₄ < 2 * Real.pi)
    (hw12 : θ₂ - θ₁ < Real.pi) (hw34 : θ₄ - θ₃ < Real.pi) :
    ∃ φ : ℝ,
      0 < Real.sin (θ₁ - φ) ∧ 0 < Real.sin (θ₂ - φ) ∧
      Real.sin (θ₃ - φ) < 0 ∧ Real.sin (θ₄ - φ) < 0 := by
  let lo := max (θ₂ + Real.pi) θ₄
  let hi := min (θ₁ + 2 * Real.pi) (θ₃ + Real.pi)
  have hlohi : lo < hi := by
    dsimp only [lo, hi]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let φ := (lo + hi) / 2
  have hlo : lo < φ := by dsimp only [φ]; linarith
  have hhi : φ < hi := by dsimp only [φ]; linarith
  have h1 : θ₂ + Real.pi < φ := lt_of_le_of_lt (le_max_left _ _) hlo
  have h2 : θ₄ < φ := lt_of_le_of_lt (le_max_right _ _) hlo
  have h3 : φ < θ₁ + 2 * Real.pi := lt_of_lt_of_le hhi (min_le_left _ _)
  have h4' : φ < θ₃ + Real.pi := lt_of_lt_of_le hhi (min_le_right _ _)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · rw [← Real.sin_add_two_pi (θ₁ - φ)]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · rw [← Real.sin_add_two_pi (θ₂ - φ)]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · have : Real.sin (θ₃ - φ) = -Real.sin (φ - θ₃) := by rw [← Real.sin_neg]; congr 1; ring
    rw [this]; linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < φ - θ₃) (by linarith : φ - θ₃ < Real.pi)]
  · have : Real.sin (θ₄ - φ) = -Real.sin (φ - θ₄) := by rw [← Real.sin_neg]; congr 1; ring
    rw [this]; linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < φ - θ₄) (by linarith : φ - θ₄ < Real.pi)]
noncomputable def q19 (dir₀ z : ℂ) : ℝ :=
  let a := (z / dir₀).arg
  if 0 ≤ a then a else a + 2 * Real.pi
lemma q16 (dir₀ z : ℂ) : 0 ≤ q19 dir₀ z ∧ q19 dir₀ z < 2 * Real.pi := by
  unfold q19; dsimp only
  have h := Complex.arg_mem_Ioc (z / dir₀)
  split_ifs with ha
  · exact ⟨ha, by linarith [h.2, Real.pi_pos]⟩
  · push Not at ha; exact ⟨by linarith [h.1], by linarith⟩
lemma q46 {dir₀ : ℂ} (hdir : dir₀ ≠ 0) : q19 dir₀ dir₀ = 0 := by
  simp [q19, div_self hdir]
lemma q64 {dir₀ z : ℂ} (hdir : dir₀ ≠ 0) (hz : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * dir₀ * Complex.exp ((q19 dir₀ z : ℂ) * Complex.I) := by
  have hne : z / dir₀ ≠ 0 := div_ne_zero hz hdir
  refine ⟨‖z / dir₀‖, norm_pos_iff.mpr hne, ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I (z / dir₀)
  have hexp : Complex.exp ((q19 dir₀ z : ℂ) * Complex.I) =
      Complex.exp (((z / dir₀).arg : ℂ) * Complex.I) := by
    unfold q19; dsimp only; split_ifs
    · rfl
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]
  calc z = (z / dir₀) * dir₀ := (div_mul_cancel₀ z hdir).symm
    _ = ((‖z / dir₀‖ : ℂ) * Complex.exp (((z / dir₀).arg : ℂ) * Complex.I)) * dir₀ := by rw [h1]
    _ = (‖z / dir₀‖ : ℂ) * dir₀ * Complex.exp (((z / dir₀).arg : ℂ) * Complex.I) := by ring
lemma q50 {v u₀ w : Point} (h : 0 < q6 v u₀ w) :
    0 < q19 (toC u₀ - toC v) (toC w - toC v) ∧ q19 (toC u₀ - toC v) (toC w - toC v) < Real.pi := by
  set dir₀ := toC u₀ - toC v
  set z := toC w - toC v
  have hdir : dir₀ ≠ 0 := fun h0 => by
    have heq : u₀ = v := Prod.ext (sub_eq_zero.mp (congr_arg Complex.re h0)) (sub_eq_zero.mp (congr_arg Complex.im h0))
    rw [heq, q155] at h; linarith
  have him : 0 < (z / dir₀).im := by
    have h1 : dir₀ = ⟨u₀.1 - v.1, u₀.2 - v.2⟩ := by apply Complex.ext <;> simp [dir₀, toC]
    have h2 : z = ⟨w.1 - v.1, w.2 - v.2⟩ := by apply Complex.ext <;> simp [z, toC]
    rw [h1, h2, Complex.div_im, Complex.normSq_eq_norm_sq]
    dsimp only
    rw [← sub_div]
    have hnum : (w.2 - v.2) * (u₀.1 - v.1) - (w.1 - v.1) * (u₀.2 - v.2) = q6 v u₀ w := by
      simp only [q6]; ring
    rw [hnum, ← h1]; exact div_pos h (sq_pos_of_pos (norm_pos_iff.mpr hdir))
  have ha_pos : 0 < (z / dir₀).arg ∧ (z / dir₀).arg < Real.pi := by
    have hne : z / dir₀ ≠ 0 := fun h0 => by simp [h0] at him
    have hsin : 0 < Real.sin (z / dir₀).arg := by
      rw [Complex.sin_arg]; exact div_pos him (norm_pos_iff.mpr hne)
    have hmem := Complex.arg_mem_Ioc (z / dir₀)
    refine ⟨?_, lt_of_le_of_ne hmem.2 (fun hpi => by rw [hpi, Real.sin_pi] at hsin; linarith)⟩
    by_contra hle; push Not at hle
    have hsin_le : Real.sin (z / dir₀).arg ≤ 0 := by
      have : Real.sin (z / dir₀).arg = -Real.sin (-(z / dir₀).arg) := by rw [Real.sin_neg, neg_neg]
      rw [this]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(z / dir₀).arg by linarith)
        (show -(z / dir₀).arg ≤ Real.pi by linarith [hmem.1])]
    linarith
  unfold q19; rw [if_pos ha_pos.1.le]
  exact ha_pos
lemma q33 {v a b : Point} {dir₀ : ℂ} (hdir : dir₀ ≠ 0)
    (ha : toC a - toC v ≠ 0) (hb : toC b - toC v ≠ 0) :
    0 < q6 v a b ↔
      (q19 dir₀ (toC a - toC v) < q19 dir₀ (toC b - toC v) ∧
        q19 dir₀ (toC b - toC v) - q19 dir₀ (toC a - toC v) < Real.pi) ∨
      (q19 dir₀ (toC b - toC v) < q19 dir₀ (toC a - toC v) ∧
        q19 dir₀ (toC b - toC v) + 2 * Real.pi - q19 dir₀ (toC a - toC v) < Real.pi) := by
  obtain ⟨r₁, hr₁, hza⟩ := q64 hdir ha
  obtain ⟨r₂, hr₂, hzb⟩ := q64 hdir hb
  set θ₁ := q19 dir₀ (toC a - toC v)
  set θ₂ := q19 dir₀ (toC b - toC v)
  have h1 := q16 dir₀ (toC a - toC v)
  have h2 := q16 dir₀ (toC b - toC v)
  have hsin : q6 v a b = r₁ * r₂ * ‖dir₀‖ ^ 2 * Real.sin (θ₂ - θ₁) := by
    have hor_im : q6 v a b = (starRingEnd ℂ (toC a - toC v) * (toC b - toC v)).im := by
      have hsub1 : toC a - toC v = ⟨a.1 - v.1, a.2 - v.2⟩ := by apply Complex.ext <;> simp [toC]
      have hsub2 : toC b - toC v = ⟨b.1 - v.1, b.2 - v.2⟩ := by apply Complex.ext <;> simp [toC]
      rw [hsub1, hsub2, Complex.mul_im]; simp only [q6, Complex.conj_re, Complex.conj_im]; ring
    rw [hor_im, hza, hzb]
    have hconj : starRingEnd ℂ ((r₁ : ℂ) * dir₀ * Complex.exp ((θ₁ : ℂ) * Complex.I)) =
        (r₁ : ℂ) * starRingEnd ℂ dir₀ * Complex.exp ((-(θ₁ : ℂ)) * Complex.I) := by
      rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    rw [hconj]
    have hnorm : starRingEnd ℂ dir₀ * dir₀ = ((‖dir₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hexp : Complex.exp ((-(θ₁ : ℂ)) * Complex.I) * Complex.exp ((θ₂ : ℂ) * Complex.I) =
        Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hprod : (r₁ : ℂ) * starRingEnd ℂ dir₀ * Complex.exp ((-(θ₁ : ℂ)) * Complex.I) *
        ((r₂ : ℂ) * dir₀ * Complex.exp ((θ₂ : ℂ) * Complex.I)) =
        ((r₁ * r₂ * ‖dir₀‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) := by
      calc (r₁ : ℂ) * starRingEnd ℂ dir₀ * Complex.exp ((-(θ₁ : ℂ)) * Complex.I) *
            ((r₂ : ℂ) * dir₀ * Complex.exp ((θ₂ : ℂ) * Complex.I))
          = (r₁ : ℂ) * (r₂ : ℂ) * (starRingEnd ℂ dir₀ * dir₀) *
            (Complex.exp ((-(θ₁ : ℂ)) * Complex.I) * Complex.exp ((θ₂ : ℂ) * Complex.I)) := by ring
        _ = ((r₁ * r₂ * ‖dir₀‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) := by
            rw [hnorm, hexp]; push_cast; ring
    rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have hpos_coef : 0 < r₁ * r₂ * ‖dir₀‖ ^ 2 := mul_pos (mul_pos hr₁ hr₂) (sq_pos_of_pos (norm_pos_iff.mpr hdir))
  rw [hsin, mul_pos_iff_of_pos_left hpos_coef]
  constructor
  · intro hs
    rcases lt_trichotomy θ₁ θ₂ with hlt | heq | hgt
    · left; refine ⟨hlt, ?_⟩
      by_contra hge; push Not at hge
      have hle : Real.sin (θ₂ - θ₁) ≤ 0 := by
        have hrew : Real.sin (θ₂ - θ₁) = -Real.sin (θ₂ - θ₁ - Real.pi) := by
          rw [Real.sin_sub_pi]; ring
        rw [hrew]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ₂ - θ₁ - Real.pi by linarith)
          (show θ₂ - θ₁ - Real.pi ≤ Real.pi by linarith)
        linarith
      linarith
    · rw [heq, sub_self, Real.sin_zero] at hs; linarith
    · right; refine ⟨hgt, ?_⟩
      by_contra hge; push Not at hge
      have hrew : Real.sin (θ₂ - θ₁) = Real.sin (θ₂ - θ₁ + 2 * Real.pi) := (Real.sin_add_two_pi _).symm
      rw [hrew] at hs
      have hle : Real.sin (θ₂ - θ₁ + 2 * Real.pi) ≤ 0 := by
        have h2 : Real.sin (θ₂ - θ₁ + 2 * Real.pi) = -Real.sin (θ₂ - θ₁ + Real.pi) := by
          have : θ₂ - θ₁ + 2 * Real.pi = (θ₂ - θ₁ + Real.pi) + Real.pi := by ring
          rw [this, Real.sin_add_pi]
        rw [h2]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ₂ - θ₁ + Real.pi by linarith)
          (show θ₂ - θ₁ + Real.pi ≤ Real.pi by linarith)
        linarith
      linarith
  · rintro (⟨hlt, hpi⟩ | ⟨hgt, hpi⟩)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hpi
    · rw [← Real.sin_add_two_pi (θ₂ - θ₁)]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
lemma q98 {n : ℕ} {pos : Fin n → Point} {C : List (Fin n)}
    (hconv : q9 pos C) {v z : Fin n} (hv : v ∈ C) (hz : z ∈ C) (hvz : v ≠ z)
    (h1 : (v, z) ∉ q4 C) (h2 : (z, v) ∉ q4 C) :
    q96 (pos v) (pos z) ⊆ q29 pos C := by
  rintro p ⟨t, ⟨ht0, ht1⟩, rfl⟩ e he
  rw [q18]
  have hov : 0 ≤ q6 (pos e.1) (pos e.2) (pos v) := by
    by_cases ha : v = e.1; · rw [ha, q12]
    · by_cases hb : v = e.2; · rw [hb, q13]
      · exact (hconv.2 e he v hv ha hb).le
  have hoz : 0 ≤ q6 (pos e.1) (pos e.2) (pos z) := by
    by_cases ha : z = e.1; · rw [ha, q12]
    · by_cases hb : z = e.2; · rw [hb, q13]
      · exact (hconv.2 e he z hz ha hb).le
  have hstrict : 0 < q6 (pos e.1) (pos e.2) (pos v) ∨ 0 < q6 (pos e.1) (pos e.2) (pos z) := by
    by_cases hve : v ≠ e.1 ∧ v ≠ e.2
    · exact Or.inl (hconv.2 e he v hv hve.1 hve.2)
    · by_cases hze : z ≠ e.1 ∧ z ≠ e.2
      · exact Or.inr (hconv.2 e he z hz hze.1 hze.2)
      · exfalso
        push Not at hve hze
        have hv_in : v = e.1 ∨ v = e.2 := by by_cases h : v = e.1; exact Or.inl h; exact Or.inr (hve h)
        have hz_in : z = e.1 ∨ z = e.2 := by by_cases h : z = e.1; exact Or.inl h; exact Or.inr (hze h)
        rcases hv_in with ha | ha <;> rcases hz_in with hb | hb
        · exact hvz (ha.trans hb.symm)
        · exact h1 (by rwa [ha, hb])
        · exact h2 (by rwa [ha, hb])
        · exact hvz (ha.trans hb.symm)
  rcases hstrict with h | h <;> nlinarith
lemma q107 {n : ℕ} {G : SimpleGraph (Fin n)} (h3 : q44 G)
    (D : q10 G) {v z : Fin n}
    (hv_out : v ∈ D.outer) (hz_out : z ∈ D.outer) (hvz_ne : v ≠ z)
    (hnot_out1 : (v, z) ∉ q4 D.outer) (hnot_out2 : (z, v) ∉ q4 D.outer)
    (i : Fin D.inner.length) (hv_in : v ∈ D.inner.get i) (hz_in : z ∈ D.inner.get i) : False := by
  have hnoiso : ∀ w : Fin n, ∃ w' : Fin n, G.Adj w w' := fun w => by
    have hdeg := q35 h3 w
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun w' => G.Adj w w').card)
    exact ⟨w', (Finset.mem_filter.mp hw').2⟩
  have hchord_disj_v : ∀ w : Fin n, w ≠ v → w ≠ z → D.pos w ∉ q96 (D.pos v) (D.pos z) := by
    intro w _ _ hw_seg
    obtain ⟨w', hww'⟩ := hnoiso w
    by_cases hadj : G.Adj v z
    · exact q21 D hadj hww' hw_seg
    · have hni1 : (v, z) ∉ q4 (D.inner.get i) := fun h => hadj ((D.inner_cyc _ (List.get_mem _ _)).2.2 _ h)
      have hni2 : (z, v) ∉ q4 (D.inner.get i) := fun h => hadj ((D.inner_cyc _ (List.get_mem _ _)).2.2 _ h).symm
      have hw_poly := q98 (D.inner_conv _ (List.get_mem _ _)) hv_in hz_in hvz_ne hni1 hni2 hw_seg
      have hopen : IsOpen (q29 D.pos (D.inner.get i)) := by
        have heq : q29 D.pos (D.inner.get i) =
            ⋂ p ∈ (q4 (D.inner.get i)).toFinset, {q | 0 < q6 (D.pos p.1) (D.pos p.2) q} := by
          ext q; simp [q29]
        rw [heq]; refine isOpen_biInter_finset fun p _ => isOpen_lt continuous_const (by unfold q6; fun_prop)
      have hcont : Continuous (segPt (D.pos w) (D.pos w')) := by unfold segPt; fun_prop
      have h0 : segPt (D.pos w) (D.pos w') 0 ∈ q29 D.pos (D.inner.get i) := by
        have : segPt (D.pos w) (D.pos w') 0 = D.pos w := by ext <;> simp [segPt]
        rwa [this]
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hopen.preimage hcont) 0 h0
      let t := min (δ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hmem := hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      exact Set.disjoint_left.mp (q25 D hww' i) ⟨t, ⟨ht_pos, ht_lt1⟩, rfl⟩ hmem
  have hchord_disj_e : ∀ p q : Fin n, G.Adj p q → p ≠ v → p ≠ z → q ≠ v → q ≠ z →
      Disjoint (q96 (D.pos p) (D.pos q)) (q96 (D.pos v) (D.pos z)) := by
    intro p q hpq hpv hpz hqv hqz
    by_cases hadj : G.Adj v z
    · have hne : q47 hpq ≠ q47 hadj := by
        intro h
        have hval := congr_arg Subtype.val h
        unfold q47 at hval
        split_ifs at hval <;> simp only [Prod.mk.injEq] at hval
        · exact hpv hval.1
        · exact hpz hval.1
        · exact hqv hval.1
        · exact hqz hval.1
      have hdisj := q106 D hne
      have hseg_eq : ∀ {a b : Fin n} (hab : G.Adj a b),
          q96 (D.pos (q47 hab).val.1) (D.pos (q47 hab).val.2) = q96 (D.pos a) (D.pos b) := by
        intro a b hab; unfold q47; split_ifs
        · rfl
        · ext x; constructor <;> rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ <;>
            exact ⟨1 - t, ⟨by linarith, by linarith⟩, by ext <;> simp [segPt] <;> ring⟩
      rwa [hseg_eq hpq, hseg_eq hadj] at hdisj
    · have hni1 : (v, z) ∉ q4 (D.inner.get i) := fun h => hadj ((D.inner_cyc _ (List.get_mem _ _)).2.2 _ h)
      have hni2 : (z, v) ∉ q4 (D.inner.get i) := fun h => hadj ((D.inner_cyc _ (List.get_mem _ _)).2.2 _ h).symm
      exact (q25 D hpq i).mono_right
        (q98 (D.inner_conv _ (List.get_mem _ _)) hv_in hz_in hvz_ne hni1 hni2)
  obtain ⟨r_out, hr_len, hr_cyc, hr_conv, hr_mem, hr_edges⟩ :=
    q37 D.outer_cyc D.outer_conv hv_out
  cases hr_eq : r_out with
  | nil => simp [hr_eq] at hr_len
  | cons u₀ t_out =>
    rw [hr_eq] at hr_edges
    have ht_ne : t_out ≠ [] := by rw [hr_eq] at hr_len; cases t_out <;> simp at hr_len ⊢
    let u_last := (u₀ :: t_out).getLast (List.cons_ne_nil u₀ t_out)
    have hvu0_out : (v, u₀) ∈ q4 D.outer :=
      (hr_edges _).mp (by simp [q4])
    have hulv_out : (u_last, v) ∈ q4 D.outer :=
      (hr_edges _).mp ((q8 (hr_h := rfl)
        (hr_l := List.getLast?_eq_some_getLast (List.cons_ne_nil u₀ t_out)) _).mpr (Or.inr (Or.inl rfl)))
    have hu0_out : u₀ ∈ D.outer := (hr_mem u₀).mp (by rw [hr_eq]; simp)
    have hul_out : u_last ∈ D.outer := (hr_mem u_last).mp (by rw [hr_eq]; exact List.mem_cons_of_mem _ (List.getLast_mem _))
    have hzu0 : z ≠ u₀ := fun h => hnot_out1 (h ▸ hvu0_out)
    have hzul : z ≠ u_last := fun h => hnot_out2 (h ▸ hulv_out)
    have hvu0_ne : v ≠ u₀ := G.ne_of_adj (D.outer_cyc.2.2 _ hvu0_out)
    have hvul_ne : v ≠ u_last := (G.ne_of_adj (D.outer_cyc.2.2 _ hulv_out)).symm
    have ho_ul : 0 < q6 (D.pos v) (D.pos z) (D.pos u_last) := by
      rw [← q36]
      exact D.outer_conv.2 (u_last, v) hulv_out z hz_out hzul hvz_ne.symm
    have ho_u0 : q6 (D.pos v) (D.pos z) (D.pos u₀) < 0 := by
      have h1 : 0 < q6 (D.pos v) (D.pos u₀) (D.pos z) :=
        D.outer_conv.2 (v, u₀) hvu0_out z hz_out hvz_ne.symm hzu0
      have := q57 (D.pos v) (D.pos u₀) (D.pos z)
      have h2 := q36 (D.pos v) (D.pos z) (D.pos u₀)
      have h3 := q57 (D.pos u₀) (D.pos v) (D.pos z)
      simp only [q6] at h1 ⊢; linarith
    obtain ⟨r_z, hrz_len, _, _, hrz_mem, hrz_edges⟩ := q37 D.outer_cyc D.outer_conv hz_out
    cases hrz_eq : r_z with
    | nil => simp [hrz_eq] at hrz_len
    | cons z₀ t_z =>
      have hzz0_out : (z, z₀) ∈ q4 D.outer := (hrz_edges _).mp (by rw [hrz_eq]; simp [q4])
      have hvz0 : v ≠ z₀ := fun h => hnot_out2 (h ▸ hzz0_out)
      have ho_zz0_v : 0 < q6 (D.pos z) (D.pos z₀) (D.pos v) :=
        D.outer_conv.2 (z, z₀) hzz0_out v hv_out hvz_ne hvz0
      have ho_vu0_z : 0 < q6 (D.pos v) (D.pos u₀) (D.pos z) :=
        D.outer_conv.2 (v, u₀) hvu0_out z hz_out hvz_ne.symm hzu0
      have hline_to_seg : ∀ x : Point, q6 (D.pos v) (D.pos z) x = 0 →
          0 < q6 (D.pos v) (D.pos u₀) x → 0 < q6 (D.pos z) (D.pos z₀) x →
          x ∈ q96 (D.pos v) (D.pos z) := by
        intro x hor0 h1 h2
        obtain ⟨t, rfl⟩ := q61 (fun h => hvz_ne (D.pos_inj h)) hor0
        rw [q18, q12, mul_zero, zero_add] at h1
        rw [q18, q12, mul_zero, add_zero] at h2
        exact ⟨t, ⟨by nlinarith, by nlinarith⟩, rfl⟩
      have hall_closed : ∀ w : Fin n, D.pos w ∈ q105 D.pos D.outer := by
        intro w e he
        by_cases hw_out : w ∈ D.outer
        · by_cases h1 : w = e.1; · rw [h1, q12]
          · by_cases h2 : w = e.2; · rw [h2, q13]
            · exact (D.outer_conv.2 e he w hw_out h1 h2).le
        · obtain ⟨w', hww'⟩ := hnoiso w
          exact (q23 D hww' hw_out e he).le
      let S : Finset (Fin n) := Finset.univ.filter fun w => 0 < q6 (D.pos v) (D.pos z) (D.pos w)
      have hsep : q104 G {v, z} S := by
        refine ⟨⟨u_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho_ul⟩⟩, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]; intro w hwS hwvz
          have hpos := (Finset.mem_filter.mp hwS).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwvz
          rcases hwvz with rfl | rfl
          · rw [q12] at hpos; linarith
          · rw [q13] at hpos; linarith
        · refine ⟨u₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
          rcases Finset.mem_union.mp hm with hS | hvz'
          · have := (Finset.mem_filter.mp hS).2; linarith
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hvz'
            rcases hvz' with h | h
            · exact hvu0_ne h.symm
            · exact hzu0 h.symm
        · intro p hpS q hpq
          have hp_pos : 0 < q6 (D.pos v) (D.pos z) (D.pos p) := (Finset.mem_filter.mp hpS).2
          by_cases hqvz : q = v ∨ q = z
          · right; rcases hqvz with rfl | rfl <;> simp
          · push Not at hqvz
            have hpv : p ≠ v := fun h => by rw [h, q12] at hp_pos; linarith
            have hpz : p ≠ z := fun h => by rw [h, q13] at hp_pos; linarith
            by_cases hq_pos : 0 < q6 (D.pos v) (D.pos z) (D.pos q)
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_pos⟩
            · exfalso
              push Not at hq_pos
              rcases eq_or_lt_of_le hq_pos with hq0 | hq_neg
              ·
                have hq_vu0 : 0 < q6 (D.pos v) (D.pos u₀) (D.pos q) := by
                  by_cases hqu0 : q = u₀
                  · rw [hqu0] at hq0; linarith
                  · by_cases hqo : q ∈ D.outer
                    · exact D.outer_conv.2 (v, u₀) hvu0_out q hqo hqvz.1 hqu0
                    · exact q23 D hpq.symm hqo (v, u₀) hvu0_out
                have hq_zz0 : 0 < q6 (D.pos z) (D.pos z₀) (D.pos q) := by
                  by_cases hqz0 : q = z₀
                  ·
                    rw [hqz0, q36] at hq0; linarith
                  · by_cases hqo : q ∈ D.outer
                    · exact D.outer_conv.2 (z, z₀) hzz0_out q hqo hqvz.2 hqz0
                    · exact q23 D hpq.symm hqo (z, z₀) hzz0_out
                exact hchord_disj_v q hqvz.1 hqvz.2 (hline_to_seg (D.pos q) hq0 hq_vu0 hq_zz0)
              ·
                let σ := q6 (D.pos v) (D.pos z) (D.pos p) /
                  (q6 (D.pos v) (D.pos z) (D.pos p) - q6 (D.pos v) (D.pos z) (D.pos q))
                have hden : 0 < q6 (D.pos v) (D.pos z) (D.pos p) - q6 (D.pos v) (D.pos z) (D.pos q) := by linarith
                have hσ0 : 0 < σ := div_pos hp_pos hden
                have hσ1 : σ < 1 := (div_lt_one hden).mpr (by linarith)
                let x := segPt (D.pos p) (D.pos q) σ
                have hx0 : q6 (D.pos v) (D.pos z) x = 0 := by
                  rw [q18]
                  dsimp only [σ]; field_simp [hden.ne']; ring
                have hp_vu0 : 0 < q6 (D.pos v) (D.pos u₀) (D.pos p) := by
                  have hpu0 : p ≠ u₀ := fun h => by rw [h] at hp_pos; linarith
                  by_cases hpo : p ∈ D.outer
                  · exact D.outer_conv.2 (v, u₀) hvu0_out p hpo hpv hpu0
                  · exact q23 D hpq hpo (v, u₀) hvu0_out
                have hq_vu0 : 0 ≤ q6 (D.pos v) (D.pos u₀) (D.pos q) := hall_closed q (v, u₀) hvu0_out
                have hx_vu0 : 0 < q6 (D.pos v) (D.pos u₀) x := by
                  rw [q18]; nlinarith
                have hp_zz0 : 0 ≤ q6 (D.pos z) (D.pos z₀) (D.pos p) := hall_closed p (z, z₀) hzz0_out
                have hq_zz0 : 0 < q6 (D.pos z) (D.pos z₀) (D.pos q) := by
                  have hqz0 : q ≠ z₀ := fun h => by rw [h, q36] at hq_neg; linarith
                  by_cases hqo : q ∈ D.outer
                  · exact D.outer_conv.2 (z, z₀) hzz0_out q hqo hqvz.2 hqz0
                  · exact q23 D hpq.symm hqo (z, z₀) hzz0_out
                have hx_zz0 : 0 < q6 (D.pos z) (D.pos z₀) x := by
                  rw [q18]; nlinarith
                exact Set.disjoint_left.mp (hchord_disj_e p q hpq hpv hpz hqvz.1 hqvz.2)
                  ⟨σ, ⟨hσ0, hσ1⟩, rfl⟩ (hline_to_seg x hx0 hx_vu0 hx_zz0)
      exact ((q40 G).mp h3).2 v z S hsep
lemma q161 {m L : ℕ} {f : Fin m → Fin L} (hf : StrictMono f)
    {a b c d : Fin m} (h : q183 a b c d) : q183 (f a) (f b) (f c) (f d) := by
  have hval : ∀ x y : Fin m, x.val < y.val → (f x).val < (f y).val := fun x y hxy => hf hxy
  have h_off : ∀ {k : ℕ} (x y : Fin k), (y.val + k - x.val) % k =
      if x.val ≤ y.val then y.val - x.val else y.val + k - x.val := by
    intro k x y
    have hx := x.isLt; have hy := y.isLt
    split_ifs with hle
    · have : y.val + k - x.val = (y.val - x.val) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold q183 at h ⊢
  rw [h_off a b, h_off a c, h_off a d] at h
  rw [h_off (f a) (f b), h_off (f a) (f c), h_off (f a) (f d)]
  have hfa := (f a).isLt; have hfb := (f b).isLt; have hfc := (f c).isLt; have hfd := (f d).isLt
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  split_ifs at h with h1 h2 h3
  all_goals
    try omega
  · have hlt1 : a.val < b.val := by omega
    have hlt2 : b.val < c.val := by omega
    have hlt3 : c.val < d.val := by omega
    have hf1 := hval a b hlt1; have hf2 := hval b c hlt2; have hf3 := hval c d hlt3
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]; omega
  · have hlt1 : a.val < b.val := by omega
    have hlt2 : b.val < c.val := by omega
    have hlt3 : d.val < a.val := by omega
    have hf1 := hval a b hlt1; have hf2 := hval b c hlt2; have hf3 := hval d a hlt3
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; omega
  · have hlt1 : a.val < b.val := by omega
    have hlt2 : c.val < d.val := by omega
    have hlt3 : d.val < a.val := by omega
    have hf1 := hval a b hlt1; have hf2 := hval c d hlt2; have hf3 := hval d a hlt3
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]; omega
  · have hlt1 : b.val < c.val := by omega
    have hlt2 : c.val < d.val := by omega
    have hlt3 : d.val < a.val := by omega
    have hf1 := hval b c hlt1; have hf2 := hval c d hlt2; have hf3 := hval d a hlt3
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
structure q179 {n : ℕ} {G : SimpleGraph (Fin n)} (D : q10 G) (v : Fin n) where
  nbrs : List (Fin n)
  nbrs_len : 3 ≤ nbrs.length
  nbrs_nd : nbrs.Nodup
  nbrs_mem_iff : ∀ u, u ∈ nbrs ↔ G.Adj v u
  dir₀ : ℂ
  dir₀_eq : dir₀ = toC (D.pos (nbrs.get ⟨0, by omega⟩)) - toC (D.pos v)
  dir₀_ne : dir₀ ≠ 0
  ang_strictMono : StrictMono (fun k : Fin nbrs.length =>
    q19 dir₀ (toC (D.pos (nbrs.get k)) - toC (D.pos v)))
  outer_start : v ∈ D.outer →
    (v, nbrs.get ⟨0, by omega⟩) ∈ q4 D.outer ∧
    (nbrs.get ⟨nbrs.length - 1, by omega⟩, v) ∈ q4 D.outer ∧
    ∀ k : Fin nbrs.length, q19 dir₀ (toC (D.pos (nbrs.get k)) - toC (D.pos v)) < Real.pi
  faceOf : Fin (if v ∈ D.outer then nbrs.length - 1 else nbrs.length) → Fin D.inner.length
  faceOf_edges : ∀ k : Fin (if v ∈ D.outer then nbrs.length - 1 else nbrs.length),
    (v, nbrs.get ⟨k.val, by have hk := k.isLt; split_ifs at hk <;> omega⟩) ∈ q4 (D.inner.get (faceOf k)) ∧
    (nbrs.get ⟨(k.val + 1) % nbrs.length, Nat.mod_lt _ (by omega)⟩, v) ∈ q4 (D.inner.get (faceOf k))
  faceOf_inj : Function.Injective faceOf
  faceOf_surj : ∀ i : Fin D.inner.length, v ∈ D.inner.get i → ∃ k, faceOf k = i
  linkCycle : List (Fin n)
  linkCycle_cyc : q60 G linkCycle
  v_not_mem_linkCycle : v ∉ linkCycle
  nbrIdx : Fin nbrs.length → Fin linkCycle.length
  nbrIdx_strictMono : StrictMono nbrIdx
  nbrIdx_get : ∀ k : Fin nbrs.length, linkCycle.get (nbrIdx k) = nbrs.get k
lemma q30 {n : ℕ} {G : SimpleGraph (Fin n)} {C : List (Fin n)} (hC : q60 G C)
    {v u₁ u₂ : Fin n} (h1 : (v, u₁) ∈ q4 C) (h2 : (v, u₂) ∈ q4 C) : u₁ = u₂ := by
  have hm2 : 2 ≤ C.length := by have := hC.1; omega
  obtain ⟨k₁, hk1v, hk1u⟩ := (q7 hm2 v u₁).mp h1
  obtain ⟨k₂, hk2v, hk2u⟩ := (q7 hm2 v u₂).mp h2
  have hk : k₁ = k₂ := List.nodup_iff_injective_get.mp hC.2.1 (hk1v.trans hk2v.symm)
  subst hk; exact hk1u.symm.trans hk2u
lemma q41 {n : ℕ} {G : SimpleGraph (Fin n)} {C : List (Fin n)} (hC : q60 G C)
    {v w₁ w₂ : Fin n} (h1 : (w₁, v) ∈ q4 C) (h2 : (w₂, v) ∈ q4 C) : w₁ = w₂ := by
  have hm2 : 2 ≤ C.length := by have := hC.1; omega
  obtain ⟨k₁, hk1w, hk1v⟩ := (q7 hm2 w₁ v).mp h1
  obtain ⟨k₂, hk2w, hk2v⟩ := (q7 hm2 w₂ v).mp h2
  have hk' : (⟨(k₁.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) =
      ⟨(k₂.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ :=
    List.nodup_iff_injective_get.mp hC.2.1 (hk1v.trans hk2v.symm)
  have hmod := congr_arg Fin.val hk'; dsimp only at hmod
  have h1lt := k₁.isLt; have h2lt := k₂.isLt
  have hk_eq : k₁ = k₂ := by
    apply Fin.ext
    by_cases h1 : k₁.val + 1 < C.length <;> by_cases h2 : k₂.val + 1 < C.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · have : k₂.val + 1 = C.length := by omega
      rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hmod; omega
    · have : k₁.val + 1 = C.length := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
    · omega
  subst hk_eq; exact hk1w.symm.trans hk2w
noncomputable def q114 {n : ℕ} {G : SimpleGraph (Fin n)} (h3 : q44 G)
    (D : q10 G) (v : Fin n) : q179 D v := by
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj v)
  have hN_card : 3 ≤ N.card := q35 h3 v
  have hN_mem : ∀ u, u ∈ N ↔ G.Adj v u := fun u => by simp [N]
  have hu₀_ex : ∃ u₀ : Fin n, G.Adj v u₀ ∧ (v ∈ D.outer → (v, u₀) ∈ q4 D.outer) := by
    by_cases hv : v ∈ D.outer
    · obtain ⟨r_out, hr_len, _, _, _, hr_edges⟩ := q37 D.outer_cyc D.outer_conv hv
      cases hr_eq : r_out with
      | nil => simp [hr_eq] at hr_len
      | cons a t =>
        have hva : (v, a) ∈ q4 D.outer := (hr_edges _).mp (by rw [hr_eq]; simp [q4])
        exact ⟨a, D.outer_cyc.2.2 _ hva, fun _ => hva⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
      exact ⟨a, (hN_mem a).mp ha, fun h => absurd h hv⟩
  let u₀ : Fin n := Classical.choose hu₀_ex
  have hu₀_adj : G.Adj v u₀ := (Classical.choose_spec hu₀_ex).1
  have hu₀_out : v ∈ D.outer → (v, u₀) ∈ q4 D.outer := (Classical.choose_spec hu₀_ex).2
  let dir₀ : ℂ := toC (D.pos u₀) - toC (D.pos v)
  have hdir₀_ne : dir₀ ≠ 0 := fun h0 => by
    have heq : D.pos u₀ = D.pos v := Prod.ext
      (sub_eq_zero.mp (congr_arg Complex.re h0)) (sub_eq_zero.mp (congr_arg Complex.im h0))
    exact G.ne_of_adj hu₀_adj (D.pos_inj heq).symm
  let θ : Fin n → ℝ := fun u => q19 dir₀ (toC (D.pos u) - toC (D.pos v))
  have hvec_ne : ∀ u : Fin n, G.Adj v u → toC (D.pos u) - toC (D.pos v) ≠ 0 := fun u hu h0 => by
    have heq : D.pos u = D.pos v := Prod.ext
      (sub_eq_zero.mp (congr_arg Complex.re h0)) (sub_eq_zero.mp (congr_arg Complex.im h0))
    exact G.ne_of_adj hu (D.pos_inj heq).symm
  have hθ_inj : ∀ u₁ u₂ : Fin n, G.Adj v u₁ → G.Adj v u₂ → θ u₁ = θ u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ heq
    obtain ⟨r₁, hr₁, hz1⟩ := q64 hdir₀_ne (hvec_ne u₁ hu₁)
    obtain ⟨r₂, hr₂, hz2⟩ := q64 hdir₀_ne (hvec_ne u₂ hu₂)
    change q19 dir₀ (toC (D.pos u₁) - toC (D.pos v)) =
      q19 dir₀ (toC (D.pos u₂) - toC (D.pos v)) at heq
    rw [← heq] at hz2
    rcases lt_trichotomy r₁ r₂ with hlt | hr | hgt
    · exfalso
      have hseg : D.pos u₁ = segPt (D.pos v) (D.pos u₂) (r₁ / r₂) := by
        have hcz : toC (D.pos u₁) - toC (D.pos v) = ((r₁ / r₂ : ℝ) : ℂ) * (toC (D.pos u₂) - toC (D.pos v)) := by
          rw [hz1, hz2]; push_cast; field_simp [hr₂.ne']
        have hre := congr_arg Complex.re hcz
        have him := congr_arg Complex.im hcz
        simp only [toC, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
        ext <;> simp only [segPt] <;> linarith
      exact q21 D hu₂ hu₁.symm ⟨r₁ / r₂, ⟨div_pos hr₁ hr₂, (div_lt_one hr₂).mpr hlt⟩, hseg.symm⟩
    · subst hr
      have hcz : toC (D.pos u₁) = toC (D.pos u₂) := sub_left_inj.mp (hz1.trans hz2.symm)
      exact D.pos_inj (Prod.ext (congr_arg Complex.re hcz) (congr_arg Complex.im hcz))
    · exfalso
      have hseg : D.pos u₂ = segPt (D.pos v) (D.pos u₁) (r₂ / r₁) := by
        have hcz : toC (D.pos u₂) - toC (D.pos v) = ((r₂ / r₁ : ℝ) : ℂ) * (toC (D.pos u₁) - toC (D.pos v)) := by
          rw [hz1, hz2]; push_cast; field_simp [hr₁.ne']
        have hre := congr_arg Complex.re hcz
        have him := congr_arg Complex.im hcz
        simp only [toC, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
        ext <;> simp only [segPt] <;> linarith
      exact q21 D hu₁ hu₂.symm ⟨r₂ / r₁, ⟨div_pos hr₂ hr₁, (div_lt_one hr₁).mpr hgt⟩, hseg.symm⟩
  let le_lex : Fin n → Fin n → Prop := fun a b => θ a < θ b ∨ (θ a = θ b ∧ a ≤ b)
  haveI : Std.Total le_lex := ⟨fun a b => by
    rcases lt_trichotomy (θ a) (θ b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)⟩
  haveI : IsTrans (Fin n) le_lex := ⟨fun a b c h1 h2 => by
    rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, le_trans hl1 hl2⟩⟩
  haveI : Std.Antisymm le_lex := ⟨fun a b h1 h2 => by
    rcases h1 with h1 | ⟨_, hl1⟩ <;> rcases h2 with h2 | ⟨_, hl2⟩
    · linarith
    · linarith
    · linarith
    · exact le_antisymm hl1 hl2⟩
  let nbrs : List (Fin n) := N.sort le_lex
  have hnbrs_len : 3 ≤ nbrs.length := by rw [Finset.length_sort]; exact hN_card
  have hnbrs_nd : nbrs.Nodup := N.sort_nodup le_lex
  have hnbrs_mem : ∀ u, u ∈ nbrs ↔ G.Adj v u := fun u => by simp [nbrs, hN_mem]
  have hang_mono : StrictMono (fun k : Fin nbrs.length => θ (nbrs.get k)) := by
    intro i j hij
    have hpw := List.pairwise_iff_get.mp (N.pairwise_sort le_lex) i j hij
    have hne : nbrs.get i ≠ nbrs.get j := fun h => ne_of_lt hij (List.nodup_iff_injective_get.mp hnbrs_nd h)
    have hi_adj : G.Adj v (nbrs.get i) := (hnbrs_mem _).mp (List.get_mem _ _)
    have hj_adj : G.Adj v (nbrs.get j) := (hnbrs_mem _).mp (List.get_mem _ _)
    rcases hpw with hlt | ⟨heq, _⟩
    · exact hlt
    · exact absurd (hθ_inj _ _ hi_adj hj_adj heq) hne
  have hnbrs_zero : nbrs.get ⟨0, by omega⟩ = u₀ := by
    obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.mp ((hnbrs_mem u₀).mpr hu₀_adj)
    have hj₀_0 : j₀ = ⟨0, by omega⟩ := by
      by_contra hne
      have hpos : (⟨0, by omega⟩ : Fin nbrs.length) < j₀ :=
        Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h => hne (Fin.ext h))
      have hlt := hang_mono hpos
      dsimp only at hlt
      rw [hj₀] at hlt
      have h0 : θ u₀ = 0 := q46 hdir₀_ne
      have hge := (q16 dir₀ (toC (D.pos (nbrs.get ⟨0, by omega⟩)) - toC (D.pos v))).1
      linarith
    rw [← hj₀_0, hj₀]
  have hdir₀_eq : dir₀ = toC (D.pos (nbrs.get ⟨0, by omega⟩)) - toC (D.pos v) := by rw [hnbrs_zero]
  have houter_start : v ∈ D.outer →
      (v, nbrs.get ⟨0, by omega⟩) ∈ q4 D.outer ∧
      (nbrs.get ⟨nbrs.length - 1, by omega⟩, v) ∈ q4 D.outer ∧
      ∀ k : Fin nbrs.length, θ (nbrs.get k) < Real.pi := by
    intro hv_out
    have hvu0 : (v, u₀) ∈ q4 D.outer := hu₀_out hv_out
    obtain ⟨r_out, hr_len, _, _, hr_mem, hr_edges⟩ := q37 D.outer_cyc D.outer_conv hv_out
    cases hr_eq : r_out with
    | nil => simp [hr_eq] at hr_len
    | cons a t =>
      rw [hr_eq] at hr_edges
      have hva : (v, a) ∈ q4 D.outer := (hr_edges _).mp (by simp [q4])
      have hau0 : a = u₀ := q30 D.outer_cyc hva hvu0
      subst hau0
      let u_last := (u₀ :: t).getLast (List.cons_ne_nil u₀ t)
      have hulv : (u_last, v) ∈ q4 D.outer :=
        (hr_edges _).mp ((q8 (hr_h := rfl)
          (hr_l := List.getLast?_eq_some_getLast (List.cons_ne_nil u₀ t)) _).mpr (Or.inr (Or.inl rfl)))
      have hul_adj : G.Adj v u_last := (D.outer_cyc.2.2 _ hulv).symm
      have hul_ne_a : u_last ≠ u₀ := fun h => q49 D.outer_cyc hvu0 (h ▸ hulv)
      have hθ_lt_pi : ∀ u : Fin n, G.Adj v u → θ u < Real.pi := by
        intro u hu
        by_cases hua : u = u₀
        · rw [hua]; dsimp only [θ]; rw [q46 hdir₀_ne]; exact Real.pi_pos
        · have hor : 0 < q6 (D.pos v) (D.pos u₀) (D.pos u) := by
            by_cases hu_out : u ∈ D.outer
            · exact D.outer_conv.2 (v, u₀) hvu0 u hu_out (G.ne_of_adj hu).symm hua
            · exact q23 D hu.symm hu_out (v, u₀) hvu0
          exact (q50 hor).2
      have hθ_le_last : ∀ u : Fin n, G.Adj v u → θ u ≤ θ u_last := by
        intro u hu
        by_cases hul : u = u_last
        · rw [hul]
        · by_cases hua : u = u₀
          · rw [hua]; dsimp only [θ]; rw [q46 hdir₀_ne]
            exact (q16 dir₀ _).1
          · have hor : 0 < q6 (D.pos v) (D.pos u) (D.pos u_last) := by
              rw [← q36]
              by_cases hu_out : u ∈ D.outer
              · exact D.outer_conv.2 (u_last, v) hulv u hu_out hul (G.ne_of_adj hu).symm
              · exact q23 D hu.symm hu_out (u_last, v) hulv
            have hiff := (q33 hdir₀_ne (hvec_ne u hu) (hvec_ne u_last hul_adj)).mp hor
            have h1 := hθ_lt_pi u hu
            have h2 := hθ_lt_pi u_last hul_adj
            have h10 := (q16 dir₀ (toC (D.pos u) - toC (D.pos v))).1
            have h20 := (q16 dir₀ (toC (D.pos u_last) - toC (D.pos v))).1
            rcases hiff with ⟨hlt, _⟩ | ⟨_, hwrap⟩
            · exact hlt.le
            · linarith
      have hlast_eq : nbrs.get ⟨nbrs.length - 1, by omega⟩ = u_last := by
        obtain ⟨j_last, hj_last⟩ := List.mem_iff_get.mp ((hnbrs_mem u_last).mpr hul_adj)
        have hjeq : j_last = ⟨nbrs.length - 1, by omega⟩ := by
          by_contra hne
          have hlt : j_last < ⟨nbrs.length - 1, by omega⟩ :=
            lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) hne
          have h1 := hang_mono hlt
          dsimp only at h1
          rw [hj_last] at h1
          have h2 := hθ_le_last (nbrs.get ⟨nbrs.length - 1, by omega⟩) ((hnbrs_mem _).mp (List.get_mem _ _))
          linarith
        rw [← hjeq, hj_last]
      exact ⟨by rwa [hnbrs_zero], by rwa [hlast_eq], fun k => hθ_lt_pi _ ((hnbrs_mem _).mp (List.get_mem _ _))⟩
  let m := nbrs.length
  let numInner := if v ∈ D.outer then m - 1 else m
  have hface_ex : ∀ k : Fin numInner,
      ∃ i : Fin D.inner.length,
        (v, nbrs.get ⟨k.val, by have hk := k.isLt; dsimp only [numInner] at hk; split_ifs at hk <;> omega⟩) ∈ q4 (D.inner.get i) ∧
        (nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩, v) ∈ q4 (D.inner.get i) := by
    intro k
    have hk_lt : k.val < m := by have hk := k.isLt; dsimp only [numInner] at hk; split_ifs at hk <;> omega
    let uk := nbrs.get ⟨k.val, hk_lt⟩
    have huk_adj : G.Adj v uk := (hnbrs_mem uk).mp (List.get_mem _ _)
    have hex_i : ∃ i : Fin D.inner.length, (v, uk) ∈ q4 (D.inner.get i) := by
      by_cases h1 : (v, uk) ∈ q4 D.outer
      · have hcard := (D.edge_outer v uk h1).2.1
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin D.inner.length => (v, uk) ∈ q4 (D.inner.get i)).card)
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      · have h2 : (uk, v) ∉ q4 D.outer := by
          intro hukv
          have hv_out : v ∈ D.outer := by
            have hm2 : 2 ≤ D.outer.length := by have := D.outer_cyc.1; omega
            obtain ⟨idx, _, hidx⟩ := (q7 hm2 uk v).mp hukv
            exact hidx ▸ List.get_mem D.outer _
          have hlast_edge := (houter_start hv_out).2.1
          have heq := q41 D.outer_cyc hukv hlast_edge
          have hk_eq := congr_arg Fin.val (List.nodup_iff_injective_get.mp hnbrs_nd heq)
          have hkis : k.val < numInner := k.isLt
          have hnum : numInner = m - 1 := if_pos hv_out
          dsimp only at hk_eq; omega
        have hcard := D.edge_inner v uk huk_adj h1 h2
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin D.inner.length => (v, uk) ∈ q4 (D.inner.get i)).card)
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    obtain ⟨i, hi_edge⟩ := hex_i
    refine ⟨i, hi_edge, ?_⟩
    let F := D.inner.get i
    have hF_cyc := D.inner_cyc F (List.get_mem _ i)
    have hF_conv := D.inner_conv F (List.get_mem _ i)
    have hv_F : v ∈ F := by
      have hm2 : 2 ≤ F.length := by have := hF_cyc.1; omega
      obtain ⟨idx, hidx, _⟩ := (q7 hm2 v uk).mp hi_edge
      exact hidx ▸ List.get_mem F idx
    obtain ⟨r_F, hr_len, hr_cyc, hr_conv, hr_mem, hr_edges⟩ := q37 hF_cyc hF_conv hv_F
    cases hr_eq : r_F with
    | nil => simp [hr_eq] at hr_len
    | cons a t =>
      rw [hr_eq] at hr_edges
      have hva : (v, a) ∈ q4 F := (hr_edges _).mp (by simp [q4])
      have hauk : a = uk := q30 hF_cyc hva hi_edge
      subst hauk
      let w := (uk :: t).getLast (List.cons_ne_nil uk t)
      have hwv : (w, v) ∈ q4 F :=
        (hr_edges _).mp ((q8 (hr_h := rfl)
          (hr_l := List.getLast?_eq_some_getLast (List.cons_ne_nil uk t)) _).mpr (Or.inr (Or.inl rfl)))
      have hw_adj : G.Adj v w := (hF_cyc.2.2 _ hwv).symm
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((hnbrs_mem w).mpr hw_adj)
      have hjk : j.val ≠ k.val := fun heq => by
        have hwk : w = uk := by rw [← hj]; congr 1; exact Fin.ext heq
        exact q49 hF_cyc hi_edge (hwk ▸ hwv)
      have hnext_eq : j = ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        by_contra hne_next
        let k' : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        let uk' := nbrs.get k'
        have huk'_adj : G.Adj v uk' := (hnbrs_mem uk').mp (List.get_mem _ _)
        have hor_kw : 0 < q6 (D.pos v) (D.pos uk) (D.pos w) := by
          have hw_F : w ∈ F := (hr_mem w).mp (by rw [hr_eq]; exact List.mem_cons_of_mem _ (List.getLast_mem _))
          have hwk_ne : w ≠ uk := fun h => q49 hF_cyc hi_edge (h ▸ hwv)
          exact hF_conv.2 (v, uk) hi_edge w hw_F (G.ne_of_adj hw_adj).symm hwk_ne
        have hiff_kw := (q33 hdir₀_ne (hvec_ne uk huk_adj) (hvec_ne w hw_adj)).mp hor_kw
        have hθk'0 := (q16 dir₀ (toC (D.pos uk') - toC (D.pos v))).1
        have hθk'2 := (q16 dir₀ (toC (D.pos uk') - toC (D.pos v))).2
        have hθk0 := (q16 dir₀ (toC (D.pos uk) - toC (D.pos v))).1
        have hθk2 := (q16 dir₀ (toC (D.pos uk) - toC (D.pos v))).2
        have hθw0 := (q16 dir₀ (toC (D.pos w) - toC (D.pos v))).1
        have hθw2 := (q16 dir₀ (toC (D.pos w) - toC (D.pos v))).2
        have hkj_ne : k'.val ≠ j.val := fun h => hne_next (Fin.ext h.symm)
        have hθ_uk_eq : θ uk = θ (nbrs.get ⟨k.val, hk_lt⟩) := rfl
        have hθ_w_eq : θ w = θ (nbrs.get j) := by rw [hj]
        have hθ_uk'_eq : θ uk' = θ (nbrs.get k') := rfl
        have hor_1 : 0 < q6 (D.pos v) (D.pos uk) (D.pos uk') := by
          rw [q33 hdir₀_ne (hvec_ne uk huk_adj) (hvec_ne uk' huk'_adj)]
          have hjlt : j.val < m := j.isLt
          by_cases hwrap : k.val + 1 < m
          · have hk'_val : k'.val = k.val + 1 := Nat.mod_eq_of_lt hwrap
            have hlt_kk' : θ uk < θ uk' := hang_mono (show (⟨k.val, hk_lt⟩ : Fin m) < k' from by rw [Fin.lt_def]; dsimp only; omega)
            left; refine ⟨hlt_kk', ?_⟩
            rcases hiff_kw with ⟨hlt_kw, hpi⟩ | ⟨hgt_kw, hpi⟩
            · have hj_gt : k'.val < j.val := by
                by_contra hle; push Not at hle
                have : j.val < k.val := by omega
                have hlt1 := hang_mono (show j < ⟨k.val, hk_lt⟩ from Fin.mk_lt_mk.mpr this)
                dsimp only at hlt1; rw [hj] at hlt1; linarith
              have hlt_k'w : θ uk' < θ w := by rw [← hj]; exact hang_mono (Fin.mk_lt_mk.mpr hj_gt)
              linarith
            · linarith
          · have hk_last : k.val = m - 1 := by omega
            have hk'_0 : k'.val = 0 := by dsimp only [k']; rw [show k.val + 1 = m by omega, Nat.mod_self]
            have hθ0 : θ uk' = 0 := by
              have : uk' = u₀ := by
                have hk'eq : k' = ⟨0, by omega⟩ := Fin.ext hk'_0
                dsimp only [uk']; rw [hk'eq, hnbrs_zero]
              rw [this]; exact q46 hdir₀_ne
            have hgt_kk' : θ uk' < θ uk := by
              have : k' < ⟨k.val, hk_lt⟩ := by rw [Fin.lt_def]; dsimp only; omega
              exact hang_mono this
            right; refine ⟨hgt_kk', ?_⟩
            rcases hiff_kw with ⟨hlt_kw, _⟩ | ⟨_, hpi⟩
            · have : j.val < k.val := by omega
              have hlt1 := hang_mono (show j < ⟨k.val, hk_lt⟩ from Fin.mk_lt_mk.mpr this)
              dsimp only at hlt1; rw [hj] at hlt1; linarith
            · linarith
        have hor_2 : 0 < q6 (D.pos w) (D.pos v) (D.pos uk') := by
          rw [q36]
          rw [q33 hdir₀_ne (hvec_ne uk' huk'_adj) (hvec_ne w hw_adj)]
          have hjlt : j.val < m := j.isLt
          by_cases hwrap : k.val + 1 < m
          · have hk'_val : k'.val = k.val + 1 := Nat.mod_eq_of_lt hwrap
            have hlt_kk' : θ uk < θ uk' := hang_mono (show (⟨k.val, hk_lt⟩ : Fin m) < k' from by rw [Fin.lt_def]; dsimp only; omega)
            rcases hiff_kw with ⟨hlt_kw, hpi⟩ | ⟨hgt_kw, hpi⟩
            · have hj_gt : k'.val < j.val := by
                by_contra hle; push Not at hle
                have : j.val < k.val := by omega
                have hlt1 := hang_mono (show j < ⟨k.val, hk_lt⟩ from Fin.mk_lt_mk.mpr this)
                dsimp only at hlt1; rw [hj] at hlt1; linarith
              have hlt_k'w : θ uk' < θ w := by rw [← hj]; exact hang_mono (Fin.mk_lt_mk.mpr hj_gt)
              exact Or.inl ⟨hlt_k'w, by linarith⟩
            · exact Or.inr ⟨by linarith, by linarith⟩
          · have hk_last : k.val = m - 1 := by omega
            have hk'_0 : k'.val = 0 := by dsimp only [k']; rw [show k.val + 1 = m by omega, Nat.mod_self]
            have hlt_k'w : θ uk' < θ w := by
              have : k' < j := by rw [Fin.lt_def]; omega
              rw [← hj]; exact hang_mono this
            rcases hiff_kw with ⟨hlt_kw, _⟩ | ⟨_, hpi⟩
            · have : j.val < k.val := by omega
              have hlt1 := hang_mono (show j < ⟨k.val, hk_lt⟩ from Fin.mk_lt_mk.mpr this)
              dsimp only at hlt1; rw [hj] at hlt1; linarith
            · have hθ0 : θ uk' = 0 := by
                have : uk' = u₀ := by
                  have hk'eq : k' = ⟨0, by omega⟩ := Fin.ext hk'_0
                  dsimp only [uk']; rw [hk'eq, hnbrs_zero]
                rw [this]; exact q46 hdir₀_ne
              exact Or.inl ⟨hlt_k'w, by linarith⟩
        let S_mid : Finset (Fin n × Fin n) := (q4 F).toFinset.filter fun e => e ≠ (v, uk) ∧ e ≠ (w, v)
        let U : Set ℝ := ⋂ e ∈ S_mid, {t : ℝ | 0 < q6 (D.pos e.1) (D.pos e.2) (segPt (D.pos v) (D.pos uk') t)}
        have hU_open : IsOpen U := isOpen_biInter_finset fun e _ =>
          isOpen_lt continuous_const (by unfold q6 segPt; fun_prop)
        have h0_U : (0 : ℝ) ∈ U := by
          simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, S_mid, Finset.mem_filter, List.mem_toFinset]
          intro e ⟨he, he1, he2⟩
          have hseg0 : segPt (D.pos v) (D.pos uk') 0 = D.pos v := by ext <;> simp [segPt]
          rw [hseg0]
          have hv1 : v ≠ e.1 := fun h => he1 (Prod.ext h.symm (q30 hF_cyc (h ▸ he) hi_edge))
          have hv2 : v ≠ e.2 := fun h => he2 (Prod.ext (q41 hF_cyc (h ▸ he) hwv) h.symm)
          exact hF_conv.2 e he v hv_F hv1 hv2
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
        let t := min (δ / 2) (1 / 2)
        have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have ht_U := hδ_sub (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
        have hin_poly : segPt (D.pos v) (D.pos uk') t ∈ q29 D.pos F := by
          intro e he
          by_cases h1 : e = (v, uk)
          · rw [h1, q18, q12, mul_zero, zero_add]; exact mul_pos ht0 hor_1
          · by_cases h2 : e = (w, v)
            · rw [h2, q18, q13, mul_zero, zero_add]; exact mul_pos ht0 hor_2
            · simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, S_mid, Finset.mem_filter, List.mem_toFinset] at ht_U
              exact ht_U e ⟨he, h1, h2⟩
        exact Set.disjoint_left.mp (q25 D huk'_adj i) ⟨t, ⟨ht0, ht1⟩, rfl⟩ hin_poly
      rw [← hnext_eq, hj]; exact hwv
  let faceOf : Fin numInner → Fin D.inner.length := fun k => Classical.choose (hface_ex k)
  have hface_edges : ∀ k : Fin numInner,
      (v, nbrs.get ⟨k.val, by have hk := k.isLt; dsimp only [numInner] at hk; split_ifs at hk <;> omega⟩) ∈ q4 (D.inner.get (faceOf k)) ∧
      (nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩, v) ∈ q4 (D.inner.get (faceOf k)) :=
    fun k => Classical.choose_spec (hface_ex k)
  have hface_inj : Function.Injective faceOf := by
    intro k₁ k₂ heq
    have h1 := (hface_edges k₁).1
    have h2 := (hface_edges k₂).1
    rw [heq] at h1
    have hu := q30 (D.inner_cyc _ (List.get_mem _ _)) h1 h2
    have hidx := congr_arg Fin.val (List.nodup_iff_injective_get.mp hnbrs_nd hu)
    dsimp only at hidx; exact Fin.ext hidx
  have hface_surj : ∀ i : Fin D.inner.length, v ∈ D.inner.get i → ∃ k, faceOf k = i := by
    intro i hvi
    have hF_cyc := D.inner_cyc _ (List.get_mem _ i)
    have hF_conv := D.inner_conv _ (List.get_mem _ i)
    obtain ⟨r_F, hr_len, _, _, _, hr_edges⟩ := q37 hF_cyc hF_conv hvi
    cases hr_eq : r_F with
    | nil => simp [hr_eq] at hr_len
    | cons a t =>
      have hva : (v, a) ∈ q4 (D.inner.get i) := (hr_edges _).mp (by rw [hr_eq]; simp [q4])
      have ha_adj : G.Adj v a := hF_cyc.2.2 _ hva
      obtain ⟨k_m, hk_m⟩ := List.mem_iff_get.mp ((hnbrs_mem a).mpr ha_adj)
      have hk_in : k_m.val < numInner := by
        dsimp only [numInner]; split_ifs with hv_out
        · by_contra hge
          have hklast : k_m = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have hlt : k_m.val < m := k_m.isLt; omega)
          have hav_out : (a, v) ∈ q4 D.outer := by
            rw [← hk_m, hklast]; exact (houter_start hv_out).2.1
          have h0 := (D.edge_outer a v hav_out).2.2
          have hmem : i ∈ Finset.univ.filter fun j : Fin D.inner.length => (v, a) ∈ q4 (D.inner.get j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩
          have hpos : 0 < (Finset.univ.filter fun j : Fin D.inner.length => (v, a) ∈ q4 (D.inner.get j)).card :=
            Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        · exact k_m.isLt
      let k : Fin numInner := ⟨k_m.val, hk_in⟩
      refine ⟨k, ?_⟩
      have hk_edge : (v, a) ∈ q4 (D.inner.get (faceOf k)) := by
        have := (hface_edges k).1
        rwa [show nbrs.get ⟨k.val, _⟩ = a from hk_m] at this
      have hcard1 : (Finset.univ.filter fun j : Fin D.inner.length => (v, a) ∈ q4 (D.inner.get j)).card = 1 := by
        by_cases h1 : (v, a) ∈ q4 D.outer
        · exact (D.edge_outer v a h1).2.1
        · have h2 : (a, v) ∉ q4 D.outer := fun hav_out => by
            have h0 := (D.edge_outer a v hav_out).2.2
            have hpos : 0 < (Finset.univ.filter fun j : Fin D.inner.length => (v, a) ∈ q4 (D.inner.get j)).card :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩⟩
            omega
          exact D.edge_inner v a ha_adj h1 h2
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
      have h1m : faceOf k ∈ ({j₀} : Finset (Fin D.inner.length)) := by
        rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_edge⟩
      have h2m : i ∈ ({j₀} : Finset (Fin D.inner.length)) := by
        rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩
      simp only [Finset.mem_singleton] at h1m h2m
      exact h1m.trans h2m.symm
  have hseg_ex : ∀ k : Fin m, ∃ s : List (Fin n),
      1 ≤ s.length ∧ s.Nodup ∧ s.head? = some (nbrs.get k) ∧
      (s ++ [nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩]).IsChain G.Adj ∧
      v ∉ s ∧ nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∉ s ∧
      (∀ z ∈ s, if h : k.val < numInner then z ∈ D.inner.get (faceOf ⟨k.val, h⟩) else z ∈ D.outer) := by
    intro k
    let uk := nbrs.get k
    let unext := nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    by_cases hk : k.val < numInner
    · let F := D.inner.get (faceOf ⟨k.val, hk⟩)
      have hF_cyc := D.inner_cyc F (List.get_mem _ _)
      have hF_conv := D.inner_conv F (List.get_mem _ _)
      have he1 := (hface_edges ⟨k.val, hk⟩).1
      have he2 := (hface_edges ⟨k.val, hk⟩).2
      have hv_F : v ∈ F := by
        have hm2 : 2 ≤ F.length := by have := hF_cyc.1; omega
        obtain ⟨idx, hidx, _⟩ := (q7 hm2 v uk).mp he1
        exact hidx ▸ List.get_mem F idx
      obtain ⟨r, hr_len, hr_cyc, _, hr_mem, hr_edges⟩ := q37 hF_cyc hF_conv hv_F
      have hr_ne : r ≠ [] := by intro h; rw [h] at hr_len; simp at hr_len
      have hr_h : r.head? = some uk := by
        cases hr_eq : r with
        | nil => exact absurd hr_eq hr_ne
        | cons a t =>
          have hva : (v, a) ∈ q4 F := (hr_edges _).mp (by rw [hr_eq]; simp [q4])
          rw [List.head?_cons, q30 hF_cyc hva he1]
      have hr_l : r.getLast? = some unext := by
        have hlast := List.getLast?_eq_some_getLast hr_ne
        have hlv : (r.getLast hr_ne, v) ∈ q4 F :=
          (hr_edges _).mp ((q8 hr_h hlast _).mpr (Or.inr (Or.inl rfl)))
        rw [hlast, q41 hF_cyc hlv he2]
      have hdrop_eq : r.dropLast ++ [unext] = r := by
        have hlast_eq : r.getLast hr_ne = unext := Option.some.inj ((List.getLast?_eq_some_getLast hr_ne).symm.trans hr_l)
        rw [← hlast_eq]; exact List.dropLast_append_getLast hr_ne
      have hr_nd : r.Nodup := (List.nodup_cons.mp hr_cyc.2.1).2
      have hv_not_r : v ∉ r := (List.nodup_cons.mp hr_cyc.2.1).1
      refine ⟨r.dropLast, by rw [List.length_dropLast]; omega, hr_nd.sublist (List.dropLast_sublist r), ?_, ?_, ?_, ?_, ?_⟩
      · cases hr_eq : r with
        | nil => exact absurd hr_eq hr_ne
        | cons a t =>
          cases t with
          | nil => rw [hr_eq] at hr_len; simp at hr_len
          | cons b u =>
            rw [hr_eq] at hr_h; simp only [List.head?_cons] at hr_h
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b u), List.head?_cons]
            exact hr_h
      · rw [hdrop_eq]
        rw [List.isChain_iff_getElem]
        intro idx hidx
        have hmem_zip : (r[idx], r[idx + 1]) ∈ r.dropLast.zip r.tail := by
          rw [List.mem_iff_getElem]
          refine ⟨idx, by simp; omega, ?_⟩
          simp [List.getElem_dropLast, List.getElem_tail]
        exact hr_cyc.2.2 _ ((q8 hr_h hr_l _).mpr (Or.inr (Or.inr hmem_zip)))
      · exact fun h => hv_not_r (List.dropLast_subset r h)
      · intro hmem
        have hnd2 := hr_nd
        rw [← hdrop_eq, List.nodup_append] at hnd2
        exact hnd2.2.2 unext hmem unext (by simp) rfl
      · intro z hz; rw [dif_pos hk]; exact (hr_mem z).mp (List.mem_cons_of_mem _ (List.dropLast_subset r hz))
    ·
      have hv_out : v ∈ D.outer := by
        dsimp only [numInner] at hk; by_contra hno; rw [if_neg hno] at hk; exact hk k.isLt
      have hk_last : k.val = m - 1 := by dsimp only [numInner] at hk; rw [if_pos hv_out] at hk; omega
      have huk_eq : uk = nbrs.get ⟨m - 1, by omega⟩ := by dsimp only [uk]; congr 1; exact Fin.ext hk_last
      have hunext_eq : unext = nbrs.get ⟨0, by omega⟩ := by
        dsimp only [unext]; congr 1; apply Fin.ext; dsimp only; rw [show k.val + 1 = m by omega, Nat.mod_self]
      have he_u0 : (v, unext) ∈ q4 D.outer := hunext_eq ▸ (houter_start hv_out).1
      have he_ul : (uk, v) ∈ q4 D.outer := huk_eq ▸ (houter_start hv_out).2.1
      obtain ⟨r, hr_len, hr_cyc, _, hr_mem, hr_edges⟩ := q37 D.outer_cyc D.outer_conv hv_out
      have hr_ne : r ≠ [] := by intro h; rw [h] at hr_len; simp at hr_len
      have hr_h : r.head? = some unext := by
        cases hr_eq : r with
        | nil => exact absurd hr_eq hr_ne
        | cons a t =>
          have hva : (v, a) ∈ q4 D.outer := (hr_edges _).mp (by rw [hr_eq]; simp [q4])
          rw [List.head?_cons, q30 D.outer_cyc hva he_u0]
      have hr_l : r.getLast? = some uk := by
        have hlast := List.getLast?_eq_some_getLast hr_ne
        have hlv : (r.getLast hr_ne, v) ∈ q4 D.outer :=
          (hr_edges _).mp ((q8 hr_h hlast _).mpr (Or.inr (Or.inl rfl)))
        rw [hlast, q41 D.outer_cyc hlv he_ul]
      let rrev := r.reverse
      have hrrev_ne : rrev ≠ [] := List.reverse_ne_nil_iff.mpr hr_ne
      have hrrev_len : 2 ≤ rrev.length := by simp [rrev, hr_len]
      have hrrev_h : rrev.head? = some uk := by rw [List.head?_reverse, hr_l]
      have hrrev_l : rrev.getLast? = some unext := by rw [List.getLast?_reverse, hr_h]
      have hdrop_eq : rrev.dropLast ++ [unext] = rrev := by
        have hlast_eq : rrev.getLast hrrev_ne = unext :=
          Option.some.inj ((List.getLast?_eq_some_getLast hrrev_ne).symm.trans hrrev_l)
        rw [← hlast_eq]; exact List.dropLast_append_getLast hrrev_ne
      have hr_nd : r.Nodup := (List.nodup_cons.mp hr_cyc.2.1).2
      have hrrev_nd : rrev.Nodup := List.nodup_reverse.mpr hr_nd
      have hv_not_r : v ∉ r := (List.nodup_cons.mp hr_cyc.2.1).1
      refine ⟨rrev.dropLast, by rw [List.length_dropLast]; omega, hrrev_nd.sublist (List.dropLast_sublist _), ?_, ?_, ?_, ?_, ?_⟩
      · cases hr_eq : rrev with
        | nil => exact absurd hr_eq hrrev_ne
        | cons a t =>
          cases t with
          | nil => rw [hr_eq] at hrrev_len; simp at hrrev_len
          | cons b u =>
            rw [hr_eq] at hrrev_h; simp only [List.head?_cons] at hrrev_h
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b u), List.head?_cons]
            exact hrrev_h
      · rw [hdrop_eq]
        have hr_chain : r.IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro idx hidx
          have hmem_zip : (r[idx], r[idx + 1]) ∈ r.dropLast.zip r.tail := by
            rw [List.mem_iff_getElem]
            refine ⟨idx, by simp; omega, ?_⟩
            simp [List.getElem_dropLast, List.getElem_tail]
          exact hr_cyc.2.2 _ ((q8 hr_h hr_l _).mpr (Or.inr (Or.inr hmem_zip)))
        exact List.isChain_reverse.mpr (hr_chain.imp fun _ _ h => h.symm)
      · exact fun h => hv_not_r (List.mem_reverse.mp (List.dropLast_subset _ h))
      · intro hmem
        have hnd2 := hrrev_nd
        rw [← hdrop_eq, List.nodup_append] at hnd2
        exact hnd2.2.2 unext hmem unext (by simp) rfl
      · intro z hz; rw [dif_neg hk]
        exact (hr_mem z).mp (List.mem_cons_of_mem _ (List.mem_reverse.mp (List.dropLast_subset _ hz)))
  let seg : Fin m → List (Fin n) := fun k => Classical.choose (hseg_ex k)
  have hseg_len : ∀ k, 1 ≤ (seg k).length := fun k => (Classical.choose_spec (hseg_ex k)).1
  have hseg_nd : ∀ k, (seg k).Nodup := fun k => (Classical.choose_spec (hseg_ex k)).2.1
  have hseg_head : ∀ k, (seg k).head? = some (nbrs.get k) := fun k => (Classical.choose_spec (hseg_ex k)).2.2.1
  have hseg_chain : ∀ k, (seg k ++ [nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩]).IsChain G.Adj :=
    fun k => (Classical.choose_spec (hseg_ex k)).2.2.2.1
  have hseg_not_v : ∀ k, v ∉ seg k := fun k => (Classical.choose_spec (hseg_ex k)).2.2.2.2.1
  have hseg_not_next : ∀ k, nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∉ seg k :=
    fun k => (Classical.choose_spec (hseg_ex k)).2.2.2.2.2.1
  have hseg_face : ∀ k z, z ∈ seg k →
      if h : k.val < numInner then z ∈ D.inner.get (faceOf ⟨k.val, h⟩) else z ∈ D.outer :=
    fun k => (Classical.choose_spec (hseg_ex k)).2.2.2.2.2.2
  have hseg_disj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → List.Disjoint (seg k₁) (seg k₂) := by
    intro k₁ k₂ hne z hz1 hz2
    have hzv : z ≠ v := fun h => hseg_not_v k₁ (h ▸ hz1)
    have hinner_chord : ∀ (k : Fin m) (hk : k.val < numInner), z ∈ seg k → z ≠ nbrs.get k →
        q96 (D.pos v) (D.pos z) ⊆ q29 D.pos (D.inner.get (faceOf ⟨k.val, hk⟩)) := by
      intro k hk hzk hzne
      let F := D.inner.get (faceOf ⟨k.val, hk⟩)
      have hF_cyc := D.inner_cyc F (List.get_mem _ _)
      have hF_conv := D.inner_conv F (List.get_mem _ _)
      have he1 := (hface_edges ⟨k.val, hk⟩).1
      have he2 := (hface_edges ⟨k.val, hk⟩).2
      have hv_F : v ∈ F := by
        have hm2 : 2 ≤ F.length := by have := hF_cyc.1; omega
        obtain ⟨idx, hidx, _⟩ := (q7 hm2 v _).mp he1
        exact hidx ▸ List.get_mem F idx
      have hz_F : z ∈ F := by have := hseg_face k z hzk; rwa [dif_pos hk] at this
      have hni1 : (v, z) ∉ q4 F := fun h => hzne (q30 hF_cyc h he1)
      have hni2 : (z, v) ∉ q4 F := fun h => hseg_not_next k ((q41 hF_cyc h he2) ▸ hzk)
      exact q98 hF_conv hv_F hz_F hzv.symm hni1 hni2
    have hmid_in : segPt (D.pos v) (D.pos z) (1 / 2) ∈ q96 (D.pos v) (D.pos z) :=
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hmix : ∀ (k_in k_out : Fin m) (hki : k_in.val < numInner), ¬ k_out.val < numInner →
        k_in ≠ k_out → z ∈ seg k_in → z ∈ seg k_out → False := by
      intro k_in k_out hki hko hne' hzi hzo
      have hv_out : v ∈ D.outer := by
        dsimp only [numInner] at hko; by_contra hno; rw [if_neg hno] at hko; exact hko k_out.isLt
      have hko_last : k_out.val = m - 1 := by dsimp only [numInner] at hko; rw [if_pos hv_out] at hko; omega
      have hz_in : z ∈ D.inner.get (faceOf ⟨k_in.val, hki⟩) := by have := hseg_face k_in z hzi; rwa [dif_pos hki] at this
      have hz_out : z ∈ D.outer := by have := hseg_face k_out z hzo; rwa [dif_neg hko] at this
      by_cases hzk : z = nbrs.get k_out
      ·
        have hzne : z ≠ nbrs.get k_in := by
          rw [hzk]; exact fun h => hne' (List.nodup_iff_injective_get.mp hnbrs_nd h).symm
        have hz_adj : G.Adj v z := (hnbrs_mem z).mp (hzk ▸ List.get_mem _ _)
        exact Set.disjoint_left.mp (q25 D hz_adj (faceOf ⟨k_in.val, hki⟩))
          hmid_in (hinner_chord k_in hki hzi hzne hmid_in)
      ·
        have hz_not_0 : z ≠ nbrs.get ⟨0, by omega⟩ := by
          intro hz0
          have hnot := hseg_not_next k_out
          have h0eq : (⟨(k_out.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp only; rw [show k_out.val + 1 = m by omega, Nat.mod_self])
          rw [h0eq, ← hz0] at hnot
          exact hnot hzo
        have hno1 : (v, z) ∉ q4 D.outer := fun h =>
          hz_not_0 (q30 D.outer_cyc h (houter_start hv_out).1)
        have hno2 : (z, v) ∉ q4 D.outer := fun h =>
          hzk (by rw [q41 D.outer_cyc h (houter_start hv_out).2.1]; congr 1; exact Fin.ext hko_last.symm)
        exact q107 h3 D hv_out hz_out hzv.symm hno1 hno2
          (faceOf ⟨k_in.val, hki⟩) (by
            have hF_cyc := D.inner_cyc _ (List.get_mem _ (faceOf ⟨k_in.val, hki⟩))
            have hm2 : 2 ≤ (D.inner.get (faceOf ⟨k_in.val, hki⟩)).length := by have := hF_cyc.1; omega
            obtain ⟨idx, hidx, _⟩ := (q7 hm2 v _).mp (hface_edges ⟨k_in.val, hki⟩).1
            rw [← hidx]; exact List.get_mem _ idx) hz_in
    by_cases hk1 : k₁.val < numInner <;> by_cases hk2 : k₂.val < numInner
    ·
      by_cases hz1k : z = nbrs.get k₁
      · have hz2k : z ≠ nbrs.get k₂ := by rw [hz1k]; exact fun h => hne (List.nodup_iff_injective_get.mp hnbrs_nd h)
        have hz_adj : G.Adj v z := (hnbrs_mem z).mp (hz1k ▸ List.get_mem _ _)
        exact Set.disjoint_left.mp (q25 D hz_adj (faceOf ⟨k₂.val, hk2⟩))
          hmid_in (hinner_chord k₂ hk2 hz2 hz2k hmid_in)
      · by_cases hz2k : z = nbrs.get k₂
        · have hz_adj : G.Adj v z := (hnbrs_mem z).mp (hz2k ▸ List.get_mem _ _)
          exact Set.disjoint_left.mp (q25 D hz_adj (faceOf ⟨k₁.val, hk1⟩))
            hmid_in (hinner_chord k₁ hk1 hz1 hz1k hmid_in)
        · have hfne : faceOf ⟨k₁.val, hk1⟩ ≠ faceOf ⟨k₂.val, hk2⟩ := fun h =>
            hne (Fin.ext (by have := congr_arg Fin.val (hface_inj h); exact this))
          exact Set.disjoint_left.mp (q38 D hfne)
            (hinner_chord k₁ hk1 hz1 hz1k hmid_in) (hinner_chord k₂ hk2 hz2 hz2k hmid_in)
    · exact hmix k₁ k₂ hk1 hk2 hne hz1 hz2
    · exact hmix k₂ k₁ hk2 hk1 hne.symm hz2 hz1
    ·
      dsimp only [numInner] at hk1 hk2
      split_ifs at hk1 hk2 with hv_out
      · exact hne (Fin.ext (by omega))
      · exact hk1 k₁.isLt
  let segs : List (List (Fin n)) := (List.finRange m).map seg
  let linkCycle : List (Fin n) := segs.flatten
  let offset : ℕ → ℕ := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), (seg j).length
  have hoffset_eq : ∀ k : ℕ, k ≤ m → ((segs.take k).flatten).length = offset k := by
    intro k hk
    induction k with
    | zero => simp [offset]
    | succ k' ih =>
      have hk' : k' < m := by omega
      have htake : segs.take (k' + 1) = segs.take k' ++ [seg ⟨k', hk'⟩] := by
        have hlen_segs : segs.length = m := by simp [segs]
        rw [List.take_succ_eq_append_getElem (by omega)]
        simp [segs]
      rw [htake, List.flatten_append, List.length_append, ih (by omega), List.flatten_singleton]
      dsimp only [offset]
      have hfilt : Finset.univ.filter (fun j : Fin m => j.val < k' + 1) =
          insert ⟨k', hk'⟩ (Finset.univ.filter (fun j : Fin m => j.val < k')) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hlen_total : linkCycle.length = offset m := by
    have h1 := hoffset_eq m le_rfl
    have h2 : segs.take m = segs := List.take_of_length_le (by simp [segs])
    rwa [h2] at h1
  have hoffset_step : ∀ k : Fin m, offset (k.val + 1) = offset k.val + (seg k).length := by
    intro k
    dsimp only [offset]
    have hfilt : Finset.univ.filter (fun j : Fin m => j.val < k.val + 1) =
        insert k (Finset.univ.filter (fun j : Fin m => j.val < k.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hoffset_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ m → offset a ≤ offset b := by
    intro a b hab _
    exact Finset.sum_le_sum_of_subset (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
  have hoffset_lt : ∀ k : Fin m, offset k.val + (seg k).length ≤ linkCycle.length := by
    intro k; rw [hlen_total, ← hoffset_step k]; exact hoffset_mono k.isLt le_rfl
  have hlink_len : 3 ≤ linkCycle.length := by
    have hle : m ≤ offset m := by
      calc m = ∑ _j : Fin m, 1 := by simp
        _ ≤ ∑ j : Fin m, (seg j).length := Finset.sum_le_sum fun j _ => hseg_len j
        _ = offset m := by dsimp only [offset]; congr 1; ext j; simp
    omega
  have hlink_getElem : ∀ (k : Fin m) (r : ℕ) (hr : r < (seg k).length),
      linkCycle[offset k.val + r]'(by have := hoffset_lt k; omega) = (seg k)[r]'hr := by
    intro k r hr
    have hsplit : segs = segs.take k.val ++ seg k :: segs.drop (k.val + 1) := by
      have hlen_segs : segs.length = m := by simp [segs]
      have hklt : k.val < segs.length := by omega
      have hget : segs[k.val]'hklt = seg k := by simp [segs]
      conv_lhs => rw [← List.take_append_drop k.val segs]
      rw [List.drop_eq_getElem_cons hklt, hget]
    have hflat : linkCycle = (segs.take k.val).flatten ++ (seg k ++ (segs.drop (k.val + 1)).flatten) := by
      dsimp only [linkCycle]; conv_lhs => rw [hsplit]
      simp [List.flatten_append, List.flatten_cons]
    have hlen1 : ((segs.take k.val).flatten).length = offset k.val := hoffset_eq k.val (by omega)
    have hget1 : (linkCycle[offset k.val + r]'(by have := hoffset_lt k; omega)) =
        ((segs.take k.val).flatten ++ (seg k ++ (segs.drop (k.val + 1)).flatten))[offset k.val + r]'(by rw [← hflat]; have := hoffset_lt k; omega) := by
      congr 1
    rw [hget1, List.getElem_append_right (by omega)]
    simp only [hlen1, Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hr]
  have hlocate : ∀ t : ℕ, t < linkCycle.length →
      ∃ (k : Fin m) (r : ℕ) (hr : r < (seg k).length), t = offset k.val + r := by
    intro t ht
    rw [hlen_total] at ht
    have hex : ∃ k : ℕ, k < m ∧ offset k ≤ t ∧ t < offset (k + 1) := by
      have haux : ∀ j : ℕ, j ≤ m → t < offset j → ∃ k < j, offset k ≤ t ∧ t < offset (k + 1) := by
        intro j
        induction j with
        | zero => intro _ h0; simp [offset] at h0
        | succ j' ih =>
          intro hj' hlt
          by_cases hle : offset j' ≤ t
          · exact ⟨j', Nat.lt_succ_self _, hle, hlt⟩
          · push Not at hle
            obtain ⟨k, hkj, h1, h2⟩ := ih (by omega) hle
            exact ⟨k, by omega, h1, h2⟩
      exact haux m le_rfl ht
    obtain ⟨k, hkm, hle, hlt⟩ := hex
    have hstep := hoffset_step ⟨k, hkm⟩
    dsimp only at hstep
    have hpos := hseg_len ⟨k, hkm⟩
    exact ⟨⟨k, hkm⟩, t - offset k, by omega, by dsimp only; omega⟩
  have hlink_nd : linkCycle.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun s hs => ?_, ?_⟩
    · simp only [segs, List.mem_map] at hs
      obtain ⟨k, _, rfl⟩ := hs
      exact hseg_nd k
    · rw [List.pairwise_map]
      refine List.nodup_finRange m |>.pairwise_of_forall_ne fun k₁ _ k₂ _ hne => hseg_disj k₁ k₂ hne
  have hlink_edges : ∀ p ∈ q4 linkCycle, G.Adj p.1 p.2 := by
    intro ⟨a, b⟩ hab
    obtain ⟨idx, hia, hib⟩ := (q7 (by omega) a b).mp hab
    obtain ⟨k, r, hr, hidx_eq⟩ := hlocate idx.val idx.isLt
    have ha_eq : a = (seg k)[r]'hr := by
      rw [← hia, List.get_eq_getElem]
      have h := hlink_getElem k r hr
      simpa [← hidx_eq] using h
    by_cases hrlast : r + 1 < (seg k).length
    · have hnext_idx : (idx.val + 1) % linkCycle.length = offset k.val + (r + 1) := by
        have hlt_len : offset k.val + (r + 1) < linkCycle.length := by have := hoffset_lt k; omega
        rw [hidx_eq, add_assoc, Nat.mod_eq_of_lt hlt_len]
      have hb_eq : b = (seg k)[r + 1]'hrlast := by
        rw [← hib, List.get_eq_getElem]
        have h := hlink_getElem k (r + 1) hrlast
        simpa [← hnext_idx] using h
      rw [ha_eq, hb_eq]
      have hch := (List.isChain_iff_getElem.mp (hseg_chain k)) r (by simp; omega)
      simp only [List.getElem_append_left hr, List.getElem_append_left hrlast] at hch
      exact hch
    · have hr_end : r + 1 = (seg k).length := by omega
      let k' : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hnext_idx : (idx.val + 1) % linkCycle.length = offset k'.val + 0 := by
        by_cases hkwrap : k.val + 1 < m
        · have hk'_val : k'.val = k.val + 1 := Nat.mod_eq_of_lt hkwrap
          have hstep := hoffset_step k
          have hlt_len : offset (k.val + 1) < linkCycle.length := by
            have := hoffset_lt k'
            have hpos := hseg_len k'
            rw [hk'_val] at this; omega
          rw [hidx_eq, add_assoc, hr_end, ← hstep, Nat.mod_eq_of_lt hlt_len, hk'_val, add_zero]
        · have hklast : k.val = m - 1 := by omega
          have hk'_val : k'.val = 0 := by dsimp only [k']; rw [show k.val + 1 = m by omega, Nat.mod_self]
          have hstep := hoffset_step k
          have htop : offset (k.val + 1) = linkCycle.length := by rw [hlen_total, show k.val + 1 = m by omega]
          rw [hidx_eq, add_assoc, hr_end, ← hstep, htop, Nat.mod_self, hk'_val]
          simp [offset]
      have hb_eq : b = nbrs.get k' := by
        rw [← hib, List.get_eq_getElem]
        have h := hlink_getElem k' 0 (by have := hseg_len k'; omega)
        have h0_head : (seg k')[0]'(by have := hseg_len k'; omega) = nbrs.get k' := by
          have hh := hseg_head k'
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by have := hseg_len k'; omega)] at hh
          exact Option.some.inj hh
        rw [h0_head] at h
        simpa [← hnext_idx] using h
      rw [ha_eq, hb_eq]
      have hch := (List.isChain_iff_getElem.mp (hseg_chain k)) r (by simp; omega)
      simp only [List.getElem_append_left hr, List.getElem_append_right (show (seg k).length ≤ r + 1 by omega),
        show r + 1 - (seg k).length = 0 by omega, List.getElem_cons_zero] at hch
      exact hch
  have hv_not_link : v ∉ linkCycle := by
    simp only [linkCycle, segs, List.mem_flatten, List.mem_map]
    rintro ⟨s, ⟨k, _, rfl⟩, hv⟩
    exact hseg_not_v k hv
  let nbrIdx : Fin m → Fin linkCycle.length := fun k => ⟨offset k.val, by have := hoffset_lt k; have := hseg_len k; omega⟩
  have hnbrIdx_mono : StrictMono nbrIdx := by
    intro k₁ k₂ hlt
    apply Fin.mk_lt_mk.mpr
    have hstep := hoffset_step k₁
    have hle := hoffset_mono (show k₁.val + 1 ≤ k₂.val by omega) (by omega)
    have hpos := hseg_len k₁
    omega
  have hnbrIdx_get : ∀ k : Fin m, linkCycle.get (nbrIdx k) = nbrs.get k := by
    intro k
    rw [List.get_eq_getElem]
    have h := hlink_getElem k 0 (by have := hseg_len k; omega)
    have h0_head : (seg k)[0]'(by have := hseg_len k; omega) = nbrs.get k := by
      have hh := hseg_head k
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by have := hseg_len k; omega)] at hh
      exact Option.some.inj hh
    simpa [nbrIdx, h0_head] using h
  exact
    { nbrs := nbrs
      nbrs_len := hnbrs_len
      nbrs_nd := hnbrs_nd
      nbrs_mem_iff := hnbrs_mem
      dir₀ := dir₀
      dir₀_eq := hdir₀_eq
      dir₀_ne := hdir₀_ne
      ang_strictMono := hang_mono
      outer_start := houter_start
      faceOf := faceOf
      faceOf_edges := hface_edges
      faceOf_inj := hface_inj
      faceOf_surj := hface_surj
      linkCycle := linkCycle
      linkCycle_cyc := ⟨hlink_len, hlink_nd, hlink_edges⟩
      v_not_mem_linkCycle := hv_not_link
      nbrIdx := nbrIdx
      nbrIdx_strictMono := hnbrIdx_mono
      nbrIdx_get := hnbrIdx_get }
inductive FaceMode
  | keepX
  | keepY
  | expandYX
  | expandXY
  deriving DecidableEq
lemma q148 {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    {F₁ : List (List (Fin n₁))} {F₂ : List (List (Fin n₂))}
    (hconn : q117 G₁ F₁)
    (f : Fin F₁.length → Fin F₂.length)
    (hstep : ∀ i j : Fin F₁.length, q88 G₁ F₁ i j → Relation.ReflTransGen (q88 G₂ F₂) (f i) (f j))
    (hreach : ∀ k : Fin F₂.length, ∃ i : Fin F₁.length, Relation.ReflTransGen (q88 G₂ F₂) k (f i)) :
    q117 G₂ F₂ := by
  have hsymm : ∀ a b, q88 G₂ F₂ a b → q88 G₂ F₂ b a := fun _ _ ⟨e, h1, h2⟩ => ⟨e, h2, h1⟩
  have hrt_symm : ∀ a b, Relation.ReflTransGen (q88 G₂ F₂) a b →
      Relation.ReflTransGen (q88 G₂ F₂) b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact .trans (.single (hsymm _ _ hbc)) ih
  have hmap : ∀ i j : Fin F₁.length, Relation.ReflTransGen (q88 G₂ F₂) (f i) (f j) := by
    intro i j
    have hij := hconn i j
    induction hij with
    | refl => exact .refl
    | tail _ hbc ih => exact .trans ih (hstep _ _ hbc)
  intro k₁ k₂
  obtain ⟨i₁, h1⟩ := hreach k₁
  obtain ⟨i₂, h2⟩ := hreach k₂
  exact .trans h1 (.trans (hmap i₁ i₂) (hrt_symm _ _ h2))
lemma q127 {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (h3G : q44 G)
    {x y : Fin (n + 1)} (hxy : G.Adj x y) (h3H : q44 (q11 G hxy)) :
    let H := q11 G hxy
    let common : Finset (Fin n) := Finset.univ.filter fun u =>
      u ≠ q14 (G.ne_of_adj hxy) ∧ G.Adj x (y.succAbove u) ∧ G.Adj y (y.succAbove u)
    Module.finrank (ZMod 2) (q58 G) = Module.finrank (ZMod 2) (q58 H) + common.card := by
  intro H common
  have hG_e := q65 G
  have hH_e := q65 H
  rw [q52 (q82 h3G)] at hG_e
  rw [q52 (q82 h3H)] at hH_e
  let v := q14 (G.ne_of_adj hxy)
  have hxv : y.succAbove v = x := q5 (G.ne_of_adj hxy)
  have hcard_eq : Fintype.card (Edge G) = Fintype.card (Edge H) + 1 + common.card := by
    let φ : Edge G → Option (Edge H ⊕ {u : Fin n // u ∈ common}) := fun e =>
      if h1 : e.val.1 = y then
        if h2 : e.val.2 = x then none
        else
          let b := q14 (show e.val.2 ≠ y from ne_of_gt (h1 ▸ e.2.1))
          have hbv : b ≠ v := fun hb => h2 (by rw [← hxv, ← hb]; exact (q5 _).symm)
          have hby : G.Adj y (y.succAbove b) := by
            rw [q5]; exact h1 ▸ e.2.2
          if hbx : G.Adj x (y.succAbove b) then
            some (Sum.inr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv, hbx, hby⟩⟩)
          else
            some (Sum.inl (q47 (show H.Adj v b from ⟨hbv.symm, Or.inr (Or.inl ⟨rfl, hby⟩)⟩)))
      else if h2 : e.val.2 = y then
        if h1x : e.val.1 = x then none
        else
          let a := q14 h1
          have hav : a ≠ v := fun ha => h1x (by rw [← hxv, ← ha]; exact (q5 _).symm)
          have hay : G.Adj y (y.succAbove a) := by
            rw [q5]; exact (h2 ▸ e.2.2).symm
          if hax : G.Adj x (y.succAbove a) then
            some (Sum.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, hax, hay⟩⟩)
          else
            some (Sum.inl (q47 (show H.Adj v a from ⟨hav.symm, Or.inr (Or.inl ⟨rfl, hay⟩)⟩)))
      else
        let a := q14 h1
        let b := q14 h2
        have hab : a ≠ b := fun h => ne_of_lt e.2.1 (by
          have h1s : y.succAbove a = e.val.1 := q5 h1
          have h2s : y.succAbove b = e.val.2 := q5 h2
          rw [← h1s, ← h2s, h])
        have hadj : G.Adj (y.succAbove a) (y.succAbove b) := by
          rw [q5, q5]; exact e.2.2
        some (Sum.inl (q47 (show H.Adj a b from ⟨hab, Or.inl hadj⟩)))
    let ψ : Option (Edge H ⊕ {u : Fin n // u ∈ common}) → Edge G := fun z =>
      match z with
      | none => q47 hxy
      | some (Sum.inr ⟨u, hu⟩) =>
        have hinfo := (Finset.mem_filter.mp hu).2
        q47 hinfo.2.2
      | some (Sum.inl f) =>
        if h1 : G.Adj (y.succAbove f.val.1) (y.succAbove f.val.2) then q47 h1
        else if h2 : f.val.1 = v then
          have hadj : G.Adj y (y.succAbove f.val.2) := by
            rcases f.2.2.2 with h | ⟨_, h⟩ | ⟨hb, _⟩
            · exact absurd h h1
            · exact h
            · exact absurd (h2.trans hb.symm) (ne_of_lt f.2.1)
          q47 hadj
        else
          have hadj : G.Adj (y.succAbove f.val.1) y := by
            rcases f.2.2.2 with h | ⟨ha, _⟩ | ⟨_, h⟩
            · exact absurd h h1
            · exact absurd ha h2
            · exact h
          q47 hadj
    have hmk_eq : ∀ {m : ℕ} {K : SimpleGraph (Fin m)} {a b : Fin m} (h : K.Adj a b) (e : Edge K),
        ((e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = a)) → q47 h = e := by
      intro m K a b h e hends
      apply Subtype.ext; unfold q47
      have hlt := e.2.1
      split_ifs with hlt'
      · rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1.symm h2.symm
        · rw [h1, h2] at hlt; exact absurd hlt (lt_asymm hlt')
      · rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hlt; exact absurd hlt hlt'
        · exact Prod.ext h1.symm h2.symm
    have hmk_ends : ∀ {m : ℕ} {K : SimpleGraph (Fin m)} {a b : Fin m} (h : K.Adj a b),
        ((q47 h).val.1 = a ∧ (q47 h).val.2 = b) ∨ ((q47 h).val.1 = b ∧ (q47 h).val.2 = a) := by
      intro m K a b h; unfold q47; split_ifs <;> simp
    have hleft : Function.LeftInverse ψ φ := by
      intro e
      dsimp only [φ]
      split_ifs with h1 h2 hbx h2' h1x hax
      · exact hmk_eq hxy e (Or.inr ⟨h1, h2⟩)
      · dsimp only [ψ]
        apply hmk_eq; left; exact ⟨h1, (q5 _).symm⟩
      · dsimp only [ψ]
        let b := q14 (show e.val.2 ≠ y from ne_of_gt (h1 ▸ e.2.1))
        have hbv : b ≠ v := fun hb => h2 (by rw [← hxv, ← hb]; exact (q5 _).symm)
        have hby : G.Adj y (y.succAbove b) := by rw [q5]; exact h1 ▸ e.2.2
        have hadj_H : H.Adj v b := ⟨hbv.symm, Or.inr (Or.inl ⟨rfl, hby⟩)⟩
        have hfe := hmk_ends hadj_H
        rcases hfe with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
        · have hnot : ¬ G.Adj (y.succAbove (q47 hadj_H).val.1) (y.succAbove (q47 hadj_H).val.2) := by
            rw [hf1, hf2, hxv]; exact hbx
          rw [dif_neg hnot, dif_pos hf1]
          apply hmk_eq; left; exact ⟨h1, by rw [hf2]; exact (q5 _).symm⟩
        · have hnot : ¬ G.Adj (y.succAbove (q47 hadj_H).val.1) (y.succAbove (q47 hadj_H).val.2) := by
            rw [hf1, hf2, hxv]; exact fun h => hbx h.symm
          rw [dif_neg hnot, dif_neg (by rw [hf1]; exact hbv)]
          apply hmk_eq; right; exact ⟨h1, by rw [hf1]; exact (q5 _).symm⟩
      · exact hmk_eq hxy e (Or.inl ⟨h1x, h2'⟩)
      · dsimp only [ψ]
        apply hmk_eq; right; exact ⟨(q5 _).symm, h2'⟩
      · dsimp only [ψ]
        let a := q14 h1
        have hav : a ≠ v := fun ha => h1x (by rw [← hxv, ← ha]; exact (q5 _).symm)
        have hay : G.Adj y (y.succAbove a) := by rw [q5]; exact (h2' ▸ e.2.2).symm
        have hadj_H : H.Adj v a := ⟨hav.symm, Or.inr (Or.inl ⟨rfl, hay⟩)⟩
        have hfe := hmk_ends hadj_H
        rcases hfe with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
        · have hnot : ¬ G.Adj (y.succAbove (q47 hadj_H).val.1) (y.succAbove (q47 hadj_H).val.2) := by
            rw [hf1, hf2, hxv]; exact hax
          rw [dif_neg hnot, dif_pos hf1]
          apply hmk_eq; right; exact ⟨by rw [hf2]; exact (q5 _).symm, h2'⟩
        · have hnot : ¬ G.Adj (y.succAbove (q47 hadj_H).val.1) (y.succAbove (q47 hadj_H).val.2) := by
            rw [hf1, hf2, hxv]; exact fun h => hax h.symm
          rw [dif_neg hnot, dif_neg (by rw [hf1]; exact hav)]
          apply hmk_eq; left; exact ⟨by rw [hf1]; exact (q5 _).symm, h2'⟩
      · dsimp only [ψ]
        let a := q14 h1
        let b := q14 h2'
        have hab : a ≠ b := fun h => ne_of_lt e.2.1 (by
          have h1s : y.succAbove a = e.val.1 := q5 h1
          have h2s : y.succAbove b = e.val.2 := q5 h2'
          rw [← h1s, ← h2s, h])
        have hadj : G.Adj (y.succAbove a) (y.succAbove b) := by rw [q5, q5]; exact e.2.2
        have hadj_H : H.Adj a b := ⟨hab, Or.inl hadj⟩
        have hfe := hmk_ends hadj_H
        rcases hfe with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
        · have hyes : G.Adj (y.succAbove (q47 hadj_H).val.1) (y.succAbove (q47 hadj_H).val.2) := by
            rw [hf1, hf2]; exact hadj
          rw [dif_pos hyes]
          apply hmk_eq; left; exact ⟨by rw [hf1]; exact (q5 _).symm, by rw [hf2]; exact (q5 _).symm⟩
        · have hyes : G.Adj (y.succAbove (q47 hadj_H).val.1) (y.succAbove (q47 hadj_H).val.2) := by
            rw [hf1, hf2]; exact hadj.symm
          rw [dif_pos hyes]
          apply hmk_eq; right; exact ⟨by rw [hf2]; exact (q5 _).symm, by rw [hf1]; exact (q5 _).symm⟩
    have hright : Function.RightInverse ψ φ := by
      rintro (_ | (f | ⟨u, hu⟩))
      · dsimp only [ψ, φ]
        rcases hmk_ends hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [dif_neg (by rw [h1]; exact G.ne_of_adj hxy), dif_pos h2, dif_pos h1]
        · rw [dif_pos h1, dif_pos h2]
      · dsimp only [ψ]
        split_ifs with h1 h2
        ·
          dsimp only [φ]
          rcases hmk_ends h1 with ⟨he1, he2⟩ | ⟨he1, he2⟩
          · rw [dif_neg (by rw [he1]; exact Fin.succAbove_ne y _), dif_neg (by rw [he2]; exact Fin.succAbove_ne y _)]
            congr 2; apply hmk_eq; left
            exact ⟨y.succAbove_right_injective (by rw [q5, he1]),
              y.succAbove_right_injective (by rw [q5, he2])⟩
          · rw [dif_neg (by rw [he1]; exact Fin.succAbove_ne y _), dif_neg (by rw [he2]; exact Fin.succAbove_ne y _)]
            congr 2; apply hmk_eq; right
            exact ⟨y.succAbove_right_injective (by rw [q5, he2]),
              y.succAbove_right_injective (by rw [q5, he1])⟩
        ·
          have hadj : G.Adj y (y.succAbove f.val.2) := by
            rcases f.2.2.2 with h | ⟨_, h⟩ | ⟨hb, _⟩
            · exact absurd h h1
            · exact h
            · exact absurd (h2.trans hb.symm) (ne_of_lt f.2.1)
          have hf2x : y.succAbove f.val.2 ≠ x := fun h => ne_of_lt f.2.1 (by
            have : f.val.2 = v := y.succAbove_right_injective (h.trans hxv.symm)
            exact h2.trans this.symm)
          have hnotx : ¬ G.Adj x (y.succAbove f.val.2) := by rwa [← hxv, ← h2]
          dsimp only [φ]
          rcases hmk_ends hadj with ⟨he1, he2⟩ | ⟨he1, he2⟩
          · rw [dif_pos he1, dif_neg (by rw [he2]; exact hf2x)]
            have hb_eq : q14 (show (q47 hadj).val.2 ≠ y from ne_of_gt (lt_of_eq_of_lt he1.symm (q47 hadj).2.1)) = f.val.2 :=
              y.succAbove_right_injective (by rw [q5, he2])
            rw [dif_neg (by rw [hb_eq]; exact hnotx)]
            congr 2; apply hmk_eq; left; exact ⟨h2, hb_eq.symm⟩
          · rw [dif_neg (by rw [he1]; exact Fin.succAbove_ne y _), dif_pos he2, dif_neg (by rw [he1]; exact hf2x)]
            have ha_eq : q14 (show (q47 hadj).val.1 ≠ y by rw [he1]; exact Fin.succAbove_ne y _) = f.val.2 :=
              y.succAbove_right_injective (by rw [q5, he1])
            rw [dif_neg (by rw [ha_eq]; exact hnotx)]
            congr 2; apply hmk_eq; left; exact ⟨h2, ha_eq.symm⟩
        ·
          have hf2v : f.val.2 = v := by
            rcases f.2.2.2 with h | ⟨ha, _⟩ | ⟨hb, _⟩
            · exact absurd h h1
            · exact absurd ha h2
            · exact hb
          have hadj : G.Adj (y.succAbove f.val.1) y := by
            rcases f.2.2.2 with h | ⟨ha, _⟩ | ⟨_, h⟩
            · exact absurd h h1
            · exact absurd ha h2
            · exact h
          have hf1x : y.succAbove f.val.1 ≠ x := fun h => h2 (y.succAbove_right_injective (h.trans hxv.symm))
          have hnotx : ¬ G.Adj x (y.succAbove f.val.1) := fun h => h1 (by rw [hf2v, hxv]; exact h.symm)
          dsimp only [φ]
          rcases hmk_ends hadj with ⟨he1, he2⟩ | ⟨he1, he2⟩
          · rw [dif_neg (by rw [he1]; exact Fin.succAbove_ne y _), dif_pos he2, dif_neg (by rw [he1]; exact hf1x)]
            have ha_eq : q14 (show (q47 hadj).val.1 ≠ y by rw [he1]; exact Fin.succAbove_ne y _) = f.val.1 :=
              y.succAbove_right_injective (by rw [q5, he1])
            rw [dif_neg (by rw [ha_eq]; exact hnotx)]
            congr 2; apply hmk_eq; right; exact ⟨ha_eq.symm, hf2v⟩
          · rw [dif_pos he1, dif_neg (by rw [he2]; exact hf1x)]
            have hb_eq : q14 (show (q47 hadj).val.2 ≠ y from ne_of_gt (lt_of_eq_of_lt he1.symm (q47 hadj).2.1)) = f.val.1 :=
              y.succAbove_right_injective (by rw [q5, he2])
            rw [dif_neg (by rw [hb_eq]; exact hnotx)]
            congr 2; apply hmk_eq; right; exact ⟨hb_eq.symm, hf2v⟩
      · have hinfo := (Finset.mem_filter.mp hu).2
        have hux : y.succAbove u ≠ x := fun h => hinfo.1 (y.succAbove_right_injective (h.trans hxv.symm))
        dsimp only [ψ, φ]
        rcases hmk_ends hinfo.2.2 with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · rw [dif_pos he1, dif_neg (by rw [he2]; exact hux)]
          have hb_eq : q14 (show (q47 hinfo.2.2).val.2 ≠ y from ne_of_gt (lt_of_eq_of_lt he1.symm (q47 hinfo.2.2).2.1)) = u :=
            y.succAbove_right_injective (by rw [q5, he2])
          rw [dif_pos (by rw [hb_eq]; exact hinfo.2.1)]
          congr 2; exact Subtype.ext hb_eq
        · rw [dif_neg (by rw [he1]; exact Fin.succAbove_ne y _), dif_pos he2, dif_neg (by rw [he1]; exact hux)]
          have ha_eq : q14 (show (q47 hinfo.2.2).val.1 ≠ y by rw [he1]; exact Fin.succAbove_ne y _) = u :=
            y.succAbove_right_injective (by rw [q5, he1])
          rw [dif_pos (by rw [ha_eq]; exact hinfo.2.1)]
          congr 2; exact Subtype.ext ha_eq
    have hequiv : Edge G ≃ Option (Edge H ⊕ {u : Fin n // u ∈ common}) := ⟨φ, ψ, hleft, hright⟩
    have hc := Fintype.card_congr hequiv
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe] at hc
    omega
  omega
lemma q119 {α : Type*} (L₁ L₂ : List α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin (L₁ ++ L₂).length => P ((L₁ ++ L₂).get j)).card =
    (Finset.univ.filter fun j : Fin L₁.length => P (L₁.get j)).card +
    (Finset.univ.filter fun j : Fin L₂.length => P (L₂.get j)).card := by
  let e : Fin L₁.length ⊕ Fin L₂.length ≃ Fin (L₁ ++ L₂).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  have hcard_eq : (Finset.univ.filter fun j : Fin (L₁ ++ L₂).length => P ((L₁ ++ L₂).get j)).card =
      (Finset.univ.filter fun s : Fin L₁.length ⊕ Fin L₂.length => P ((L₁ ++ L₂).get (e s))).card := by
    refine Finset.card_bij (fun j _ => e.symm j) (fun j hj => ?_) (fun j₁ _ j₂ _ h => e.symm.injective h) (fun s hs => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hj ⊢; exact hj
    · refine ⟨e s, ?_, e.symm_apply_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs
  rw [hcard_eq]
  have hsplit : (Finset.univ.filter fun s : Fin L₁.length ⊕ Fin L₂.length => P ((L₁ ++ L₂).get (e s))) =
      (Finset.univ.filter fun j : Fin L₁.length => P (L₁.get j)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter fun j : Fin L₂.length => P (L₂.get j)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases s with
    | inl i =>
      simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false, exists_eq_right]
      have hget : (L₁ ++ L₂).get (e (Sum.inl i)) = L₁.get i := by
        simp [e, List.get_eq_getElem, List.getElem_append_left i.isLt]
      rw [hget]
    | inr j =>
      simp only [reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right]
      have hget : (L₁ ++ L₂).get (e (Sum.inr j)) = L₂.get j := by
        simp [e, List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right L₁.length j.val)]
      rw [hget]
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro s h1 h2
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
  rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
lemma q54 {num m : ℕ} (P : Fin num → Prop) [DecidablePred P]
    (k₀ : Fin m) (Q : Prop) (hiff : ∀ k : Fin num, P k ↔ k.val = k₀.val ∧ Q) :
    (Finset.univ.filter P).card = if k₀.val < num ∧ Q then 1 else 0 := by
  split_ifs with hcond
  · have h1 : Finset.univ.filter P = {⟨k₀.val, hcond.1⟩} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hiff k]; exact ⟨fun h => h.1, fun h => ⟨h, hcond.2⟩⟩
    rw [h1]; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk; rw [hiff k] at hk; exact hcond ⟨hk.1 ▸ k.isLt, hk.2⟩
lemma q51 {n : ℕ} (y : Fin (n + 1)) (F : List (Fin n)) (hF2 : 2 ≤ F.length)
    (a b : Fin n) :
    (y.succAbove a, y.succAbove b) ∈ q4 (F.map y.succAbove) ↔ (a, b) ∈ q4 F := by
  rw [q7 (by rw [List.length_map]; exact hF2), q7 hF2]
  constructor
  · rintro ⟨idx, h1, h2⟩
    refine ⟨⟨idx.val, by rw [← List.length_map (f := y.succAbove)]; exact idx.isLt⟩, ?_, ?_⟩
    · simp only [List.get_eq_getElem, List.getElem_map] at h1
      exact y.succAbove_right_injective (by simpa [List.get_eq_getElem] using h1)
    · simp only [List.get_eq_getElem, List.getElem_map, List.length_map] at h2
      exact y.succAbove_right_injective (by simpa [List.get_eq_getElem] using h2)
  · rintro ⟨idx, h1, h2⟩
    refine ⟨⟨idx.val, by rw [List.length_map]; exact idx.isLt⟩, ?_, ?_⟩
    · simp only [List.get_eq_getElem, List.getElem_map]; rw [← h1, List.get_eq_getElem]
    · simp only [List.get_eq_getElem, List.getElem_map, List.length_map]; rw [← h2, List.get_eq_getElem]
lemma q42 {n : ℕ} {x y : Fin (n + 1)} {v : Fin n} (hxv : y.succAbove v = x)
    (F : List (Fin n)) (hF2 : 2 ≤ F.length) (hvF : v ∉ F) (p q : Fin (n + 1))
    (hxy_any : p = x ∨ p = y ∨ q = x ∨ q = y) :
    (p, q) ∉ q4 (F.map y.succAbove) := by
  intro hmem
  obtain ⟨idx, h1, h2⟩ := (q7 (by rw [List.length_map]; exact hF2) p q).mp hmem
  have hp_m : p ∈ F.map y.succAbove := h1 ▸ List.get_mem _ idx
  have hq_m : q ∈ F.map y.succAbove := h2 ▸ List.get_mem _ _
  have hx_not : x ∉ F.map y.succAbove := by
    intro h; obtain ⟨u, hu, hux⟩ := List.mem_map.mp h
    exact hvF ((y.succAbove_right_injective (hux.trans hxv.symm)) ▸ hu)
  have hy_not : y ∉ F.map y.succAbove := by
    intro h; obtain ⟨u, _, huy⟩ := List.mem_map.mp h; exact Fin.succAbove_ne y u huy
  rcases hxy_any with rfl | rfl | rfl | rfl
  · exact hx_not hp_m
  · exact hy_not hp_m
  · exact hx_not hq_m
  · exact hy_not hq_m
lemma q121 {α β : Type*} (f : α → β) : ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    exact congrArg (List.cons (f a)) (q121 f (b :: t))
lemma q122 {n : ℕ} (y : Fin (n + 1)) (r_F : List (Fin n)) (a b : Fin n) :
    (y.succAbove a, y.succAbove b) ∈ (r_F.map y.succAbove).dropLast.zip (r_F.map y.succAbove).tail ↔
    (a, b) ∈ r_F.dropLast.zip r_F.tail := by
  have hlen_d : (r_F.map y.succAbove).dropLast = r_F.dropLast.map y.succAbove := q121 y.succAbove r_F
  have hlen_t : (r_F.map y.succAbove).tail = r_F.tail.map y.succAbove := List.map_tail.symm
  rw [hlen_d, hlen_t, List.zip_map, List.mem_map]
  constructor
  · rintro ⟨⟨u, w'⟩, hmem, heq⟩
    have hu : u = a := y.succAbove_right_injective (congr_arg Prod.fst heq)
    have hw : w' = b := y.succAbove_right_injective (congr_arg Prod.snd heq)
    rwa [← hu, ← hw]
  · intro hmem; exact ⟨(a, b), hmem, rfl⟩
lemma q154 {n : ℕ} {x y : Fin (n + 1)} {v : Fin n} (hxv : y.succAbove v = x)
    (r_F : List (Fin n)) (hv_not : v ∉ r_F) (p q : Fin (n + 1))
    (hxy_any : p = x ∨ p = y ∨ q = x ∨ q = y) :
    (p, q) ∉ (r_F.map y.succAbove).dropLast.zip (r_F.map y.succAbove).tail := by
  intro hmem
  have hp_m : p ∈ r_F.map y.succAbove := List.dropLast_subset _ (List.of_mem_zip hmem).1
  have hq_m : q ∈ r_F.map y.succAbove := List.mem_of_mem_tail (List.of_mem_zip hmem).2
  have hx_not : x ∉ r_F.map y.succAbove := by
    intro h; obtain ⟨u, hu, hux⟩ := List.mem_map.mp h
    exact hv_not ((y.succAbove_right_injective (hux.trans hxv.symm)) ▸ hu)
  have hy_not : y ∉ r_F.map y.succAbove := by
    intro h; obtain ⟨u, _, huy⟩ := List.mem_map.mp h; exact Fin.succAbove_ne y u huy
  rcases hxy_any with rfl | rfl | rfl | rfl
  · exact hx_not hp_m
  · exact hy_not hp_m
  · exact hx_not hq_m
  · exact hy_not hq_m
def q73 {m : ℕ} (hm : 0 < m) (r : ℕ) (k : Fin m) : Fin m :=
  ⟨(k.val + m - r % m) % m, Nat.mod_lt _ hm⟩
lemma q17 {m : ℕ} (hm : 0 < m) (r : ℕ) (k : Fin m) :
    q15 hm r (q73 hm r k) = k := by
  apply Fin.ext; dsimp only [q15, q73]
  have hrm : r % m < m := Nat.mod_lt r hm
  have hk := k.isLt
  rw [← Nat.mod_add_mod, Nat.add_mod_mod]
  have h1 : r % m + (k.val + m - r % m) = k.val + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
lemma q22 {m : ℕ} (hm : 0 < m) (r : ℕ) (i : Fin m) :
    q73 hm r (q15 hm r i) = i := by
  apply Fin.ext; dsimp only [q15, q73]
  have hrm : r % m < m := Nat.mod_lt r hm
  have hi := i.isLt
  have h1 : (r + i.val) % m = (r % m + i.val) % m := (Nat.mod_add_mod r m i.val).symm
  rw [h1]
  by_cases hlt : r % m + i.val < m
  · rw [Nat.mod_eq_of_lt hlt, show r % m + i.val + m - r % m = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have h2 : (r % m + i.val) % m = r % m + i.val - m := by
      have : r % m + i.val = (r % m + i.val - m) + m := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2, show r % m + i.val - m + m - r % m = i.val by omega, Nat.mod_eq_of_lt hi]
lemma q136 {m : ℕ} (hm : 0 < m) (k : Fin m) :
    ((k.val + m - 1) % m + 1) % m = k.val := by
  have hk := k.isLt
  by_cases hk0 : k.val = 0
  · have hmod : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hk0, zero_add, hmod, show m - 1 + 1 = m by omega, Nat.mod_self]
  · have hmod : (k.val - 1) % m = k.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show k.val + m - 1 = (k.val - 1) + m by omega, Nat.add_mod_right, hmod,
        show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hk]
lemma q168 {m : ℕ} (hm : 0 < m) (r : ℕ) (k : Fin m) :
    q15 hm r ⟨((q73 hm r k).val + m - 1) % m, Nat.mod_lt _ hm⟩ =
      ⟨(k.val + m - 1) % m, Nat.mod_lt _ hm⟩ := by
  set i := q73 hm r k
  apply Fin.ext; dsimp only [q15]
  have h1 : (r + i.val) % m = k.val := congr_arg Fin.val (q17 hm r k)
  set q := (r + (i.val + m - 1) % m) % m
  have hstep : (q + 1) % m = k.val := by
    dsimp only [q]
    rw [Nat.mod_add_mod, add_assoc, ← Nat.add_mod_mod, q136 hm i, h1]
  have hlt1 : q < m := Nat.mod_lt _ hm
  have hk := k.isLt
  by_cases hk0 : k.val = 0
  · have hmod : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hk0, zero_add, hmod]; rw [hk0] at hstep
    by_contra hne
    have hlt2 : q + 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt2] at hstep; omega
  · have hmod : (k.val - 1) % m = k.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show k.val + m - 1 = (k.val - 1) + m by omega, Nat.add_mod_right, hmod]
    by_cases hlast : q = m - 1
    · rw [hlast, show m - 1 + 1 = m by omega, Nat.mod_self] at hstep; omega
    · have hlt2 : q + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt2] at hstep; omega
noncomputable def q74 {n : ℕ} {G : SimpleGraph (Fin n)} {pos : Fin n → Point}
    (F : List (Fin n)) (hcyc : q60 G F) (hconv : q9 pos F)
    {v : Fin n} (hv : v ∈ F) : List (Fin n) :=
  Classical.choose (q37 hcyc hconv hv)
lemma q150 {n : ℕ} {G : SimpleGraph (Fin n)} {pos : Fin n → Point}
    (F : List (Fin n)) (hcyc : q60 G F) (hconv : q9 pos F)
    {v : Fin n} (hv : v ∈ F) :
    let r_F := q74 F hcyc hconv hv
    2 ≤ r_F.length ∧ q60 G (v :: r_F) ∧ q9 pos (v :: r_F) ∧
    (∀ w, w ∈ v :: r_F ↔ w ∈ F) ∧ (∀ p, p ∈ q4 (v :: r_F) ↔ p ∈ q4 F) :=
  Classical.choose_spec (q37 hcyc hconv hv)
def q26 {n : ℕ} (x y : Fin (n + 1)) (mode : FaceMode) (r_list : List (Fin n)) : List (Fin (n + 1)) :=
  let r' := r_list.map y.succAbove
  match mode with
  | FaceMode.keepX => x :: r'
  | FaceMode.keepY => y :: r'
  | FaceMode.expandYX => y :: x :: r'
  | FaceMode.expandXY => x :: y :: r'
lemma q137 {n : ℕ} {G : SimpleGraph (Fin n)} {pos : Fin n → Point}
    {x y : Fin (n + 1)} (hxy_ne : x ≠ y) {v : Fin n} (hxv : y.succAbove v = x)
    (F : List (Fin n)) (hcyc : q60 G F) (hconv : q9 pos F) (hv : v ∈ F)
    (mode : FaceMode) (p_end q_end : Fin n)
    (hr_h : (q74 F hcyc hconv hv).head? = some p_end)
    (hr_l : (q74 F hcyc hconv hv).getLast? = some q_end) :
    let F' := q26 x y mode (q74 F hcyc hconv hv)
    (∀ a b : Fin n, a ≠ v → b ≠ v → ((y.succAbove a, y.succAbove b) ∈ q4 F' ↔ (a, b) ∈ q4 F)) ∧
    ((x, y) ∈ q4 F' ↔ mode = FaceMode.expandXY) ∧
    ((y, x) ∈ q4 F' ↔ mode = FaceMode.expandYX) ∧
    (∀ u : Fin n, u ≠ v → ((x, y.succAbove u) ∈ q4 F' ↔ u = p_end ∧ (mode = FaceMode.keepX ∨ mode = FaceMode.expandYX))) ∧
    (∀ u : Fin n, u ≠ v → ((y.succAbove u, x) ∈ q4 F' ↔ u = q_end ∧ (mode = FaceMode.keepX ∨ mode = FaceMode.expandXY))) ∧
    (∀ u : Fin n, u ≠ v → ((y, y.succAbove u) ∈ q4 F' ↔ u = p_end ∧ (mode = FaceMode.keepY ∨ mode = FaceMode.expandXY))) ∧
    (∀ u : Fin n, u ≠ v → ((y.succAbove u, y) ∈ q4 F' ↔ u = q_end ∧ (mode = FaceMode.keepY ∨ mode = FaceMode.expandYX))) := by
  set r_F := q74 F hcyc hconv hv
  have hspec := q150 F hcyc hconv hv
  dsimp only at hspec
  have hv_not : v ∉ r_F := (List.nodup_cons.mp hspec.2.1.2.1).1
  have hr'_h : (r_F.map y.succAbove).head? = some (y.succAbove p_end) := by rw [List.head?_map, hr_h]; rfl
  have hr'_l : (r_F.map y.succAbove).getLast? = some (y.succAbove q_end) := by rw [List.getLast?_map, hr_l]; rfl
  have hnz := q154 hxv r_F hv_not
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hav hbv
    have hax : y.succAbove a ≠ x := fun h => hav (y.succAbove_right_injective (h.trans hxv.symm))
    have hbx : y.succAbove b ≠ x := fun h => hbv (y.succAbove_right_injective (h.trans hxv.symm))
    have hay : y.succAbove a ≠ y := Fin.succAbove_ne y a
    have hby : y.succAbove b ≠ y := Fin.succAbove_ne y b
    have h1 : (y.succAbove a, y.succAbove b) ∈ q4 (q26 x y mode r_F) ↔
        (y.succAbove a, y.succAbove b) ∈ (r_F.map y.succAbove).dropLast.zip (r_F.map y.succAbove).tail := by
      cases mode with
      | keepX => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hax, hbx]
      | keepY => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hay, hby]
      | expandYX => dsimp only [q26]; rw [q20 hr'_h hr'_l]; simp [hax, hbx, hay, hby]
      | expandXY => dsimp only [q26]; rw [q27 hr'_h hr'_l]; simp [hax, hbx, hay, hby]
    have h2 : (a, b) ∈ q4 F ↔ (a, b) ∈ r_F.dropLast.zip r_F.tail := by
      rw [← hspec.2.2.2.2, q8 hr_h hr_l]; simp [hav, hbv]
    rw [h1, h2, q122]
  · have hnot := hnz x y (Or.inl rfl)
    have hne_p : y ≠ y.succAbove p_end := (Fin.succAbove_ne y p_end).symm
    have hne_q : x ≠ y.succAbove q_end := fun h => hv_not ((y.succAbove_right_injective (hxv.trans h)) ▸ List.mem_of_getLast? hr_l)
    cases mode with
    | keepX => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hne_p, hne_q]
    | keepY => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hxy_ne, hne_q]
    | expandYX => dsimp only [q26]; rw [q20 hr'_h hr'_l]; simp [hnot, hxy_ne, hne_p, hne_q]
    | expandXY => dsimp only [q26]; rw [q27 hr'_h hr'_l]; simp
  · have hnot := hnz y x (Or.inr (Or.inl rfl))
    have hne_p : x ≠ y.succAbove p_end := fun h => hv_not ((y.succAbove_right_injective (hxv.trans h)) ▸ List.mem_of_head? hr_h)
    have hne_q : y ≠ y.succAbove q_end := (Fin.succAbove_ne y q_end).symm
    cases mode with
    | keepX => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hxy_ne.symm, hne_q]
    | keepY => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hne_p, hxy_ne]
    | expandYX => dsimp only [q26]; rw [q20 hr'_h hr'_l]; simp
    | expandXY => dsimp only [q26]; rw [q27 hr'_h hr'_l]; simp [hnot, hxy_ne.symm, hne_p, hne_q]
  · intro u huv
    have hnot := hnz x (y.succAbove u) (Or.inl rfl)
    have hux : y.succAbove u ≠ x := fun h => huv (y.succAbove_right_injective (h.trans hxv.symm))
    have huy : y.succAbove u ≠ y := Fin.succAbove_ne y u
    have hinj : y.succAbove u = y.succAbove p_end ↔ u = p_end := ⟨fun h => y.succAbove_right_injective h, congr_arg _⟩
    cases mode with
    | keepX => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hux, hinj]
    | keepY => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hxy_ne, huy]
    | expandYX => dsimp only [q26]; rw [q20 hr'_h hr'_l]; simp [hnot, hxy_ne, huy, hinj]
    | expandXY => dsimp only [q26]; rw [q27 hr'_h hr'_l]; simp [hnot, hxy_ne, hux, huy]
  · intro u huv
    have hnot := hnz (y.succAbove u) x (Or.inr (Or.inr (Or.inl rfl)))
    have hux : y.succAbove u ≠ x := fun h => huv (y.succAbove_right_injective (h.trans hxv.symm))
    have huy : y.succAbove u ≠ y := Fin.succAbove_ne y u
    have hinj : y.succAbove u = y.succAbove q_end ↔ u = q_end := ⟨fun h => y.succAbove_right_injective h, congr_arg _⟩
    cases mode with
    | keepX => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hux, hinj]
    | keepY => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hxy_ne, huy]
    | expandYX => dsimp only [q26]; rw [q20 hr'_h hr'_l]; simp [hnot, hxy_ne, hux, huy]
    | expandXY => dsimp only [q26]; rw [q27 hr'_h hr'_l]; simp [hnot, hux, huy, hinj]
  · intro u huv
    have hnot := hnz y (y.succAbove u) (Or.inr (Or.inl rfl))
    have hux : y.succAbove u ≠ x := fun h => huv (y.succAbove_right_injective (h.trans hxv.symm))
    have huy : y.succAbove u ≠ y := Fin.succAbove_ne y u
    have hinj : y.succAbove u = y.succAbove p_end ↔ u = p_end := ⟨fun h => y.succAbove_right_injective h, congr_arg _⟩
    cases mode with
    | keepX => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hxy_ne.symm, hux]
    | keepY => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, huy, hinj]
    | expandYX => dsimp only [q26]; rw [q20 hr'_h hr'_l]; simp [hnot, hxy_ne.symm, hux, huy]
    | expandXY => dsimp only [q26]; rw [q27 hr'_h hr'_l]; simp [hnot, hxy_ne.symm, hux, hinj]
  · intro u huv
    have hnot := hnz (y.succAbove u) y (Or.inr (Or.inr (Or.inr rfl)))
    have hux : y.succAbove u ≠ x := fun h => huv (y.succAbove_right_injective (h.trans hxv.symm))
    have huy : y.succAbove u ≠ y := Fin.succAbove_ne y u
    have hinj : y.succAbove u = y.succAbove q_end ↔ u = q_end := ⟨fun h => y.succAbove_right_injective h, congr_arg _⟩
    cases mode with
    | keepX => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, hxy_ne.symm, hux]
    | keepY => dsimp only [q26]; rw [q8 hr'_h hr'_l]; simp [hnot, huy, hinj]
    | expandYX => dsimp only [q26]; rw [q20 hr'_h hr'_l]; simp [hnot, hux, huy, hinj]
    | expandXY => dsimp only [q26]; rw [q27 hr'_h hr'_l]; simp [hnot, hxy_ne.symm, hux, huy]
structure q45 {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (h3G : q44 G)
    {x y : Fin (n + 1)} (hxy : G.Adj x y)
    (h3H : q44 (q11 G hxy))
    (D : q10 (q11 G hxy))
    (L : q179 D (q14 (G.ne_of_adj hxy))) where
  r : ℕ
  a : Fin L.nbrs.length
  ha1 : 1 ≤ a.val
  hX_iff : ∀ i : Fin L.nbrs.length,
    G.Adj x (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r i))) ↔ i.val ≤ a.val
  hY_iff : ∀ i : Fin L.nbrs.length,
    G.Adj y (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r i))) ↔
      a.val < i.val ∨
      (i = a ∧ G.Adj y (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r a)))) ∨
      (i.val = 0 ∧ G.Adj y (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨0, by have := L.nbrs_len; omega⟩))))
  hY2 : 2 ≤ (Finset.univ.filter fun k : Fin L.nbrs.length => G.Adj y (y.succAbove (L.nbrs.get k))).card
  d : Point
  hd_ne : d ≠ (0, 0)
  hsign_wa : G.Adj y (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r a))) →
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r a)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2)
  hsign_w0 : G.Adj y (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨0, by have := L.nbrs_len; omega⟩))) →
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2)
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨0, by have := L.nbrs_len; omega⟩)))
  hsign_k1_in : ¬ G.Adj y (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r a))) →
    ¬ (q14 (G.ne_of_adj hxy) ∈ D.outer ∧ (q15 (by have := L.nbrs_len; omega) r a).val = L.nbrs.length - 1) →
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r a)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2) ∧
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨(a.val + 1) % L.nbrs.length, Nat.mod_lt _ (by have := L.nbrs_len; omega)⟩)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2)
  hsign_k1_out : ¬ G.Adj y (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r a))) →
    q14 (G.ne_of_adj hxy) ∈ D.outer →
    (q15 (by have := L.nbrs_len; omega) r a).val = L.nbrs.length - 1 →
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2)
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r a))) ∧
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2)
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨(a.val + 1) % L.nbrs.length, Nat.mod_lt _ (by have := L.nbrs_len; omega)⟩)))
  hsign_k2_in : a.val < L.nbrs.length - 1 →
    ¬ G.Adj y (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨0, by have := L.nbrs_len; omega⟩))) →
    ¬ (q14 (G.ne_of_adj hxy) ∈ D.outer ∧ (@q15 L.nbrs.length (by have := L.nbrs_len; omega) r ⟨L.nbrs.length - 1, by have := L.nbrs_len; omega⟩).val = L.nbrs.length - 1) →
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2)
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨L.nbrs.length - 1, by have := L.nbrs_len; omega⟩))) ∧
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2)
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨0, by have := L.nbrs_len; omega⟩)))
  hsign_k2_out : a.val < L.nbrs.length - 1 →
    ¬ G.Adj y (y.succAbove (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨0, by have := L.nbrs_len; omega⟩))) →
    q14 (G.ne_of_adj hxy) ∈ D.outer →
    (@q15 L.nbrs.length (by have := L.nbrs_len; omega) r ⟨L.nbrs.length - 1, by have := L.nbrs_len; omega⟩).val = L.nbrs.length - 1 →
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨L.nbrs.length - 1, by have := L.nbrs_len; omega⟩)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2) ∧
    0 < q6 (D.pos (q14 (G.ne_of_adj hxy)))
      (D.pos (L.nbrs.get (q15 (by have := L.nbrs_len; omega) r ⟨0, by have := L.nbrs_len; omega⟩)))
      ((D.pos (q14 (G.ne_of_adj hxy))).1 + d.1, (D.pos (q14 (G.ne_of_adj hxy))).2 + d.2)
namespace q45
variable {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {h3G : q44 G}
    {x y : Fin (n + 1)} {hxy : G.Adj x y}
    {h3H : q44 (q11 G hxy)}
    {D : q10 (q11 G hxy)}
    {L : q179 D (q14 (G.ne_of_adj hxy))}
noncomputable abbrev v (_ : q45 h3G hxy h3H D L) : Fin n := q14 (G.ne_of_adj hxy)
abbrev m (_ : q45 h3G hxy h3H D L) : ℕ := L.nbrs.length
lemma hm3 (S : q45 h3G hxy h3H D L) : 3 ≤ S.m := L.nbrs_len
lemma hm_pos (S : q45 h3G hxy h3H D L) : 0 < S.m := by have := S.hm3; omega
noncomputable abbrev numInner (S : q45 h3G hxy h3H D L) : ℕ := if S.v ∈ D.outer then S.m - 1 else S.m
def kOfInner (S : q45 h3G hxy h3H D L) (k : Fin S.numInner) : Fin S.m :=
  ⟨k.val, by have hk := k.isLt; have := L.nbrs_len; dsimp only [numInner] at hk; split_ifs at hk <;> omega⟩
def lastIdx (S : q45 h3G hxy h3H D L) : Fin S.m :=
  ⟨S.m - 1, by have := S.hm3; omega⟩
def w (S : q45 h3G hxy h3H D L) (i : Fin S.m) : Fin n :=
  L.nbrs.get (q15 S.hm_pos S.r i)
def wa (S : q45 h3G hxy h3H D L) : Fin n := S.w S.a
def w0 (S : q45 h3G hxy h3H D L) : Fin n := S.w ⟨0, S.hm_pos⟩
def inYa (S : q45 h3G hxy h3H D L) : Prop := G.Adj y (y.succAbove S.wa)
def inY0 (S : q45 h3G hxy h3H D L) : Prop := G.Adj y (y.succAbove S.w0)
lemma hxwa_ne (S : q45 h3G hxy h3H D L) : x ≠ y.succAbove S.wa := G.ne_of_adj ((S.hX_iff S.a).mpr le_rfl)
lemma hxw0_ne (S : q45 h3G hxy h3H D L) : x ≠ y.succAbove S.w0 := G.ne_of_adj ((S.hX_iff ⟨0, S.hm_pos⟩).mpr (Nat.zero_le _))
lemma hwa_ne_w0 (S : q45 h3G hxy h3H D L) : S.wa ≠ S.w0 := fun h => by
  have h1 := List.nodup_iff_injective_get.mp L.nbrs_nd h
  have h2 := congr_arg (q73 S.hm_pos S.r) h1
  rw [q22, q22] at h2
  have h3 := congr_arg Fin.val h2; dsimp only at h3; have := S.ha1; omega
lemma ha_last_inY (S : q45 h3G hxy h3H D L) (ha_eq : S.a.val = S.m - 1) : S.inYa ∧ S.inY0 := by
  have hsub : (Finset.univ.filter fun k : Fin S.m => G.Adj y (y.succAbove (L.nbrs.get k))) ⊆
      (if S.inYa then {q15 S.hm_pos S.r S.a} else ∅) ∪
      (if S.inY0 then {q15 S.hm_pos S.r ⟨0, S.hm_pos⟩} else ∅) := by
    intro k hk
    have hyk := (Finset.mem_filter.mp hk).2
    have h1 := (S.hY_iff (q73 S.hm_pos S.r k)).mp (by rwa [q17])
    have hlt_a : ¬ S.a.val < (q73 S.hm_pos S.r k).val := by have := (q73 S.hm_pos S.r k).isLt; omega
    rcases h1 with hbad | ⟨heq, hya⟩ | ⟨heq0, hy0⟩
    · exact absurd hbad hlt_a
    · rw [Finset.mem_union, if_pos (show S.inYa from hya)]; left; rw [Finset.mem_singleton, ← heq, q17]
    · rw [Finset.mem_union, if_pos (show S.inY0 from hy0)]; right; rw [Finset.mem_singleton]
      have : q73 S.hm_pos S.r k = ⟨0, S.hm_pos⟩ := Fin.ext heq0
      rw [← this, q17]
  have hcard := Finset.card_le_card hsub
  have hle : ((if S.inYa then ({q15 S.hm_pos S.r S.a} : Finset (Fin S.m)) else ∅) ∪
      (if S.inY0 then {q15 S.hm_pos S.r ⟨0, S.hm_pos⟩} else ∅)).card ≤
      (if S.inYa then 1 else 0) + (if S.inY0 then 1 else 0) := by
    calc _ ≤ (if S.inYa then ({q15 S.hm_pos S.r S.a} : Finset (Fin S.m)) else ∅).card +
             (if S.inY0 then ({q15 S.hm_pos S.r ⟨0, S.hm_pos⟩} : Finset (Fin S.m)) else ∅).card := Finset.card_union_le _ _
      _ = (if S.inYa then 1 else 0) + (if S.inY0 then 1 else 0) := by split_ifs <;> simp
  have hcomb : 2 ≤ (if S.inYa then 1 else 0) + (if S.inY0 then 1 else 0) := le_trans (le_trans S.hY2 hcard) hle
  by_cases h1 : S.inYa <;> by_cases h2 : S.inY0 <;> simp [h1, h2] at hcomb
  exact ⟨h1, h2⟩
noncomputable def sectorMode (S : q45 h3G hxy h3H D L) (isOuter : Bool) (k : Fin S.m) : FaceMode :=
  let t := (q73 S.hm_pos S.r k).val
  if t < S.a.val then FaceMode.keepX
  else if t = S.a.val then
    if S.inYa then FaceMode.keepY
    else if isOuter then FaceMode.expandXY else FaceMode.expandYX
  else if t < S.m - 1 then FaceMode.keepY
  else
    if S.inY0 then FaceMode.keepY
    else if isOuter then FaceMode.expandYX else FaceMode.expandXY
noncomputable def outer' (S : q45 h3G hxy h3H D L) : List (Fin (n + 1)) :=
  if hv : S.v ∈ D.outer then
    q26 x y (S.sectorMode true S.lastIdx)
      (q74 D.outer D.outer_cyc D.outer_conv hv)
  else D.outer.map y.succAbove
noncomputable def innerMain (S : q45 h3G hxy h3H D L) : List (List (Fin (n + 1))) :=
  List.ofFn fun i : Fin D.inner.length =>
    if hv : S.v ∈ D.inner.get i then
      let k_in := Classical.choose (L.faceOf_surj i hv)
      q26 x y (S.sectorMode false (S.kOfInner k_in))
        (q74 (D.inner.get i) (D.inner_cyc _ (List.get_mem _ i)) (D.inner_conv _ (List.get_mem _ i)) hv)
    else (D.inner.get i).map y.succAbove
noncomputable def extraA (S : q45 h3G hxy h3H D L) : List (List (Fin (n + 1))) :=
  if S.inYa then [[x, y.succAbove S.wa, y]] else []
noncomputable def extra0 (S : q45 h3G hxy h3H D L) : List (List (Fin (n + 1))) :=
  if S.inY0 then [[x, y, y.succAbove S.w0]] else []
noncomputable def inner' (S : q45 h3G hxy h3H D L) : List (List (Fin (n + 1))) :=
  S.innerMain ++ S.extraA ++ S.extra0
noncomputable def pos0 (S : q45 h3G hxy h3H D L) : Fin (n + 1) → Point := fun z =>
  if hz : z = y then D.pos S.v else D.pos (q14 hz)
noncomputable def posε (S : q45 h3G hxy h3H D L) (ε : ℝ) : Fin (n + 1) → Point := fun z =>
  if z = y then ((S.pos0 x).1 + ε * S.d.1, (S.pos0 x).2 + ε * S.d.2) else S.pos0 z
lemma pos0_x (S : q45 h3G hxy h3H D L) : S.pos0 x = D.pos S.v := by
  dsimp only [pos0]; rw [dif_neg (G.ne_of_adj hxy)]
lemma pos0_succ (S : q45 h3G hxy h3H D L) (u : Fin n) : S.pos0 (y.succAbove u) = D.pos u := by
  dsimp only [pos0]; rw [dif_neg (Fin.succAbove_ne y u)]
  congr 1; exact y.succAbove_right_injective (q5 (Fin.succAbove_ne y u))
lemma innerMain_len (S : q45 h3G hxy h3H D L) : S.innerMain.length = D.inner.length := by
  simp [innerMain]
lemma innerMain_get_of_mem (S : q45 h3G hxy h3H D L) (i : Fin D.inner.length) (hv : S.v ∈ D.inner.get i) :
    S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩ =
      q26 x y (S.sectorMode false (S.kOfInner (Classical.choose (L.faceOf_surj i hv))))
        (q74 (D.inner.get i) (D.inner_cyc _ (List.get_mem _ i)) (D.inner_conv _ (List.get_mem _ i)) hv) := by
  dsimp only [innerMain]
  rw [List.get_eq_getElem, List.getElem_ofFn]
  exact dif_pos hv
lemma innerMain_get_of_not_mem (S : q45 h3G hxy h3H D L) (i : Fin D.inner.length) (hv : S.v ∉ D.inner.get i) :
    S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩ = (D.inner.get i).map y.succAbove := by
  dsimp only [innerMain]
  rw [List.get_eq_getElem, List.getElem_ofFn]
  exact dif_neg hv
lemma rotTail_outer_ends (S : q45 h3G hxy h3H D L) (hv : S.v ∈ D.outer) :
    (q74 D.outer D.outer_cyc D.outer_conv hv).head? = some (L.nbrs.get ⟨0, S.hm_pos⟩) ∧
    (q74 D.outer D.outer_cyc D.outer_conv hv).getLast? = some (L.nbrs.get S.lastIdx) := by
  have hspec := q150 D.outer D.outer_cyc D.outer_conv hv
  dsimp only at hspec
  have hr_ne : q74 D.outer D.outer_cyc D.outer_conv hv ≠ [] := by
    intro h; have h2 := hspec.1; rw [h] at h2; simp at h2
  have hh : (q74 D.outer D.outer_cyc D.outer_conv hv).head? = some (L.nbrs.get ⟨0, S.hm_pos⟩) := by
    cases hreq : q74 D.outer D.outer_cyc D.outer_conv hv with
    | nil => exact absurd hreq hr_ne
    | cons a0 t0 =>
      have h1 : (S.v, a0) ∈ q4 D.outer := (hspec.2.2.2.2 _).mp (by rw [hreq]; simp [q4])
      rw [List.head?_cons, q30 D.outer_cyc h1 (L.outer_start hv).1]
  have hl : (q74 D.outer D.outer_cyc D.outer_conv hv).getLast? = some (L.nbrs.get S.lastIdx) := by
    have hlast := List.getLast?_eq_some_getLast hr_ne
    have h1 : ((q74 D.outer D.outer_cyc D.outer_conv hv).getLast hr_ne, S.v) ∈ q4 D.outer :=
      (hspec.2.2.2.2 _).mp ((q8 hh hlast _).mpr (Or.inr (Or.inl rfl)))
    rw [hlast, q41 D.outer_cyc h1 (L.outer_start hv).2.1]; rfl
  exact ⟨hh, hl⟩
lemma rotTail_inner_ends (S : q45 h3G hxy h3H D L) (i : Fin D.inner.length) (hv : S.v ∈ D.inner.get i) :
    let k_in := Classical.choose (L.faceOf_surj i hv)
    let k_m := S.kOfInner k_in
    (q74 (D.inner.get i) (D.inner_cyc _ (List.get_mem _ i)) (D.inner_conv _ (List.get_mem _ i)) hv).head? =
      some (L.nbrs.get k_m) ∧
    (q74 (D.inner.get i) (D.inner_cyc _ (List.get_mem _ i)) (D.inner_conv _ (List.get_mem _ i)) hv).getLast? =
      some (L.nbrs.get ⟨(k_m.val + 1) % S.m, Nat.mod_lt _ S.hm_pos⟩) := by
  intro k_in k_m
  have hfk : L.faceOf k_in = i := Classical.choose_spec (L.faceOf_surj i hv)
  have hF_cyc := D.inner_cyc _ (List.get_mem _ i)
  have hF_conv := D.inner_conv _ (List.get_mem _ i)
  have hspec := q150 (D.inner.get i) hF_cyc hF_conv hv
  dsimp only at hspec
  have hr_ne : q74 (D.inner.get i) hF_cyc hF_conv hv ≠ [] := by
    intro h; have h2 := hspec.1; rw [h] at h2; simp at h2
  have he1 : (S.v, L.nbrs.get k_m) ∈ q4 (D.inner.get i) := by rw [← hfk]; exact (L.faceOf_edges k_in).1
  have he2 : (L.nbrs.get ⟨(k_m.val + 1) % S.m, Nat.mod_lt _ S.hm_pos⟩, S.v) ∈ q4 (D.inner.get i) := by
    rw [← hfk]; exact (L.faceOf_edges k_in).2
  have hh : (q74 (D.inner.get i) hF_cyc hF_conv hv).head? = some (L.nbrs.get k_m) := by
    cases hreq : q74 (D.inner.get i) hF_cyc hF_conv hv with
    | nil => exact absurd hreq hr_ne
    | cons a0 t0 =>
      have h1 : (S.v, a0) ∈ q4 (D.inner.get i) := (hspec.2.2.2.2 _).mp (by rw [hreq]; simp [q4])
      rw [List.head?_cons, q30 hF_cyc h1 he1]
  have hl : (q74 (D.inner.get i) hF_cyc hF_conv hv).getLast? = some (L.nbrs.get ⟨(k_m.val + 1) % S.m, Nat.mod_lt _ S.hm_pos⟩) := by
    have hlast := List.getLast?_eq_some_getLast hr_ne
    have h1 : ((q74 (D.inner.get i) hF_cyc hF_conv hv).getLast hr_ne, S.v) ∈ q4 (D.inner.get i) :=
      (hspec.2.2.2.2 _).mp ((q8 hh hlast _).mpr (Or.inr (Or.inl rfl)))
    rw [hlast, q41 hF_cyc h1 he2]
  exact ⟨hh, hl⟩
lemma innerMain_faceOf_edges (S : q45 h3G hxy h3H D L) (k : Fin S.numInner) :
    let F' := S.innerMain.get ⟨(L.faceOf k).val, by rw [S.innerMain_len]; exact (L.faceOf k).isLt⟩
    let k_m := S.kOfInner k
    let mode := S.sectorMode false k_m
    let p_end := L.nbrs.get k_m
    let q_end := L.nbrs.get ⟨(k_m.val + 1) % S.m, Nat.mod_lt _ S.hm_pos⟩
    (∀ a b : Fin n, a ≠ S.v → b ≠ S.v → ((y.succAbove a, y.succAbove b) ∈ q4 F' ↔ (a, b) ∈ q4 (D.inner.get (L.faceOf k)))) ∧
    ((x, y) ∈ q4 F' ↔ mode = FaceMode.expandXY) ∧
    ((y, x) ∈ q4 F' ↔ mode = FaceMode.expandYX) ∧
    (∀ u : Fin n, u ≠ S.v → ((x, y.succAbove u) ∈ q4 F' ↔ u = p_end ∧ (mode = FaceMode.keepX ∨ mode = FaceMode.expandYX))) ∧
    (∀ u : Fin n, u ≠ S.v → ((y.succAbove u, x) ∈ q4 F' ↔ u = q_end ∧ (mode = FaceMode.keepX ∨ mode = FaceMode.expandXY))) ∧
    (∀ u : Fin n, u ≠ S.v → ((y, y.succAbove u) ∈ q4 F' ↔ u = p_end ∧ (mode = FaceMode.keepY ∨ mode = FaceMode.expandXY))) ∧
    (∀ u : Fin n, u ≠ S.v → ((y.succAbove u, y) ∈ q4 F' ↔ u = q_end ∧ (mode = FaceMode.keepY ∨ mode = FaceMode.expandYX))) := by
  let i := L.faceOf k
  let k_m := S.kOfInner k
  have hv_i : S.v ∈ D.inner.get i := by
    have h1 := (L.faceOf_edges k).1
    have hcyc := D.inner_cyc _ (List.get_mem _ i)
    have hlen2 : 2 ≤ (D.inner.get i).length := by have := hcyc.1; omega
    obtain ⟨idx, hidx, _⟩ := (q7 hlen2 S.v _).mp h1
    exact hidx ▸ List.get_mem _ idx
  have hch : Classical.choose (L.faceOf_surj i hv_i) = k :=
    L.faceOf_inj (Classical.choose_spec (L.faceOf_surj i hv_i))
  have hget : S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩ =
      q26 x y (S.sectorMode false k_m)
        (q74 (D.inner.get i) (D.inner_cyc _ (List.get_mem _ i)) (D.inner_conv _ (List.get_mem _ i)) hv_i) := by
    rw [S.innerMain_get_of_mem i hv_i, hch]
  have hends := S.rotTail_inner_ends i hv_i
  dsimp only at hends
  rw [hch] at hends
  have happ := q137 (G.ne_of_adj hxy) (q5 (G.ne_of_adj hxy))
    (D.inner.get i) (D.inner_cyc _ (List.get_mem _ i)) (D.inner_conv _ (List.get_mem _ i)) hv_i
    (S.sectorMode false k_m) _ _ hends.1 hends.2
  simpa only [hget, i, k_m] using happ
lemma outer_edges_of_mem (S : q45 h3G hxy h3H D L) (hvo : S.v ∈ D.outer) :
    let mode := S.sectorMode true S.lastIdx
    let p_end := L.nbrs.get ⟨0, S.hm_pos⟩
    let q_end := L.nbrs.get S.lastIdx
    (∀ a b : Fin n, a ≠ S.v → b ≠ S.v → ((y.succAbove a, y.succAbove b) ∈ q4 S.outer' ↔ (a, b) ∈ q4 D.outer)) ∧
    ((x, y) ∈ q4 S.outer' ↔ mode = FaceMode.expandXY) ∧
    ((y, x) ∈ q4 S.outer' ↔ mode = FaceMode.expandYX) ∧
    (∀ u : Fin n, u ≠ S.v → ((x, y.succAbove u) ∈ q4 S.outer' ↔ u = p_end ∧ (mode = FaceMode.keepX ∨ mode = FaceMode.expandYX))) ∧
    (∀ u : Fin n, u ≠ S.v → ((y.succAbove u, x) ∈ q4 S.outer' ↔ u = q_end ∧ (mode = FaceMode.keepX ∨ mode = FaceMode.expandXY))) ∧
    (∀ u : Fin n, u ≠ S.v → ((y, y.succAbove u) ∈ q4 S.outer' ↔ u = p_end ∧ (mode = FaceMode.keepY ∨ mode = FaceMode.expandXY))) ∧
    (∀ u : Fin n, u ≠ S.v → ((y.succAbove u, y) ∈ q4 S.outer' ↔ u = q_end ∧ (mode = FaceMode.keepY ∨ mode = FaceMode.expandYX))) := by
  have hout : S.outer' = q26 x y (S.sectorMode true S.lastIdx)
      (q74 D.outer D.outer_cyc D.outer_conv hvo) := dif_pos hvo
  have hends := S.rotTail_outer_ends hvo
  have happ := q137 (G.ne_of_adj hxy) (q5 (G.ne_of_adj hxy))
    D.outer D.outer_cyc D.outer_conv hvo (S.sectorMode true S.lastIdx) _ _ hends.1 hends.2
  simpa only [hout] using happ
lemma surg_v_face_ok (S : q45 h3G hxy h3H D L)
    (F : List (Fin n)) (hcyc : q60 (q11 G hxy) F) (hconv : q9 D.pos F)
    (hv : S.v ∈ F) (isOuter : Bool) (k : Fin S.m)
    (hisO : isOuter = true → S.v ∈ D.outer ∧ k.val = S.m - 1)
    (hisI : isOuter = false → S.v ∈ D.outer → k.val < S.m - 1)
    (hr_h : (q74 F hcyc hconv hv).head? = some (if isOuter then L.nbrs.get ⟨0, S.hm_pos⟩ else L.nbrs.get k))
    (hr_l : (q74 F hcyc hconv hv).getLast? =
      some (if isOuter then L.nbrs.get S.lastIdx
        else L.nbrs.get ⟨(k.val + 1) % S.m, Nat.mod_lt _ S.hm_pos⟩)) :
    let F' := q26 x y (S.sectorMode isOuter k) (q74 F hcyc hconv hv)
    q60 G F' ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → q9 (S.posε ε) F' := by
  have hxv : y.succAbove S.v = x := q5 (G.ne_of_adj hxy)
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hm3 := S.hm3
  have hm_pos := S.hm_pos
  have hm_def : S.m = L.nbrs.length := rfl
  let r_F := q74 F hcyc hconv hv
  have hspec := q150 F hcyc hconv hv
  dsimp only at hspec
  have hr_len2 : 2 ≤ r_F.length := hspec.1
  let r' := r_F.map y.succAbove
  have hr'_len : r'.length = r_F.length := List.length_map _
  have hr'_nd : r'.Nodup := (List.nodup_cons.mp hspec.2.1.2.1).2.map y.succAbove_right_injective
  have hv_not : S.v ∉ r_F := (List.nodup_cons.mp hspec.2.1.2.1).1
  have hx_not_r' : x ∉ r' := by
    intro hx; obtain ⟨u, hu, hux⟩ := List.mem_map.mp hx
    exact hv_not ((y.succAbove_right_injective (hux.trans hxv.symm)) ▸ hu)
  have hy_not_r' : y ∉ r' := by
    intro hy; obtain ⟨u, _, huy⟩ := List.mem_map.mp hy; exact Fin.succAbove_ne y u huy
  let p_end := if isOuter then L.nbrs.get ⟨0, hm_pos⟩ else L.nbrs.get k
  let q_end := if isOuter then L.nbrs.get S.lastIdx else L.nbrs.get ⟨(k.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩
  have hr'_h : r'.head? = some (y.succAbove p_end) := by rw [List.head?_map, hr_h]; rfl
  have hr'_l : r'.getLast? = some (y.succAbove q_end) := by rw [List.getLast?_map, hr_l]; rfl
  have hmid_adj : ∀ e ∈ r'.dropLast.zip r'.tail, G.Adj e.1 e.2 := by
    intro ⟨a', b'⟩ hab
    have hlen_d : r'.dropLast = r_F.dropLast.map y.succAbove := q121 y.succAbove r_F
    have hlen_t : r'.tail = r_F.tail.map y.succAbove := List.map_tail.symm
    rw [hlen_d, hlen_t, List.zip_map, List.mem_map] at hab
    obtain ⟨⟨u, w'⟩, huw, heq⟩ := hab
    have ha' : y.succAbove u = a' := congr_arg Prod.fst heq
    have hb' : y.succAbove w' = b' := congr_arg Prod.snd heq
    rw [← ha', ← hb']
    have hu_in : u ∈ r_F := List.dropLast_subset _ (List.of_mem_zip huw).1
    have hw_in : w' ∈ r_F := List.mem_of_mem_tail (List.of_mem_zip huw).2
    have huv : u ≠ S.v := fun h => hv_not (h ▸ hu_in)
    have hwv : w' ≠ S.v := fun h => hv_not (h ▸ hw_in)
    have hmem : (u, w') ∈ q4 (S.v :: r_F) :=
      (q8 hr_h hr_l (u, w')).mpr (Or.inr (Or.inr huw))
    rcases (hspec.2.1.2.2 (u, w') hmem).2 with hG | ⟨hu_v, _⟩ | ⟨hw_v, _⟩
    · exact hG
    · exact absurd hu_v huv
    · exact absurd hw_v hwv
  have hconv0 : q9 S.pos0 (x :: r') := by
    have hmap : (S.v :: r_F).map y.succAbove = x :: r' := by simp [r', hxv]
    refine ⟨by simp only [List.length_cons, hr'_len]; omega, fun e he z hz hz1 hz2 => ?_⟩
    rw [← hmap] at he hz
    obtain ⟨w_z, hw_z, rfl⟩ := List.mem_map.mp hz
    have hlen_r : 2 ≤ r_F.length := hspec.1
    have hm2 : 2 ≤ (S.v :: r_F).length := by simp only [List.length_cons]; omega
    obtain ⟨idx, h1, h2⟩ := (q7 (by rw [List.length_map]; exact hm2) e.1 e.2).mp he
    let idx' : Fin (S.v :: r_F).length := ⟨idx.val, by rw [← List.length_map (f := y.succAbove)]; exact idx.isLt⟩
    let u₁ := (S.v :: r_F).get idx'
    let u₂ := (S.v :: r_F).get ⟨(idx'.val + 1) % (S.v :: r_F).length, Nat.mod_lt _ (by omega)⟩
    have he1 : e.1 = y.succAbove u₁ := by rw [← h1, List.get_eq_getElem, List.getElem_map]; rfl
    have he2 : e.2 = y.succAbove u₂ := by rw [← h2, List.get_eq_getElem, List.getElem_map]; simp [idx', u₂, List.get_eq_getElem]
    have he_mem : (u₁, u₂) ∈ q4 (S.v :: r_F) := (q7 hm2 u₁ u₂).mpr ⟨idx', rfl, rfl⟩
    rw [he1, he2, S.pos0_succ, S.pos0_succ, S.pos0_succ]
    exact hspec.2.2.1.2 (u₁, u₂) he_mem w_z hw_z (fun h => hz1 (by rw [he1, h])) (fun h => hz2 (by rw [he2, h]))
  have hkeepY_conv : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → q9 (S.posε ε) (y :: r') := by
    have hconv_y0 : q9 S.pos0 (y :: r') := by
      have hpos_y0 : S.pos0 y = S.pos0 x := by simp [pos0]
      refine ⟨by simp only [List.length_cons, hr'_len]; omega, fun e he z hz hz1 hz2 => ?_⟩
      let sw : Fin (n + 1) → Fin (n + 1) := fun u => if u = y then x else u
      have hsw_pos : ∀ u, S.pos0 (sw u) = S.pos0 u := fun u => by dsimp only [sw]; split_ifs with h; rw [h, hpos_y0]; rfl
      have hsw_inj : ∀ u₁ ∈ y :: r', ∀ u₂ ∈ y :: r', sw u₁ = sw u₂ → u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂ heq; dsimp only [sw] at heq; split_ifs at heq with h1 h2
        · exact h1.trans h2.symm
        · exfalso; rcases List.mem_cons.mp hu₂ with rfl | hu₂'; exact h2 rfl; exact hx_not_r' (heq ▸ hu₂')
        · exfalso; rcases List.mem_cons.mp hu₁ with rfl | hu₁'; exact h1 rfl; exact hx_not_r' (heq.symm ▸ hu₁')
        · exact heq
      have hsw_list : (y :: r').map sw = x :: r' := by
        simp only [List.map_cons, sw, ↓reduceIte, List.cons.injEq, true_and]
        have hid : r'.map (fun u => if u = y then x else u) = r'.map id :=
          List.map_congr_left fun u hu => if_neg (show u ≠ y from fun h => hy_not_r' (h ▸ hu))
        rw [hid, List.map_id]
      rw [← hsw_pos e.1, ← hsw_pos e.2, ← hsw_pos z]
      have hlen_r : 2 ≤ r_F.length := hspec.1
      have hm2 : 2 ≤ (y :: r').length := by simp only [List.length_cons, hr'_len]; omega
      obtain ⟨idx, h1, h2⟩ := (q7 hm2 e.1 e.2).mp he
      have he_mem : (sw e.1, sw e.2) ∈ q4 (x :: r') := by
        rw [← hsw_list, q7 (by rw [List.length_map]; exact hm2)]
        refine ⟨⟨idx.val, by rw [List.length_map]; exact idx.isLt⟩, ?_, ?_⟩
        · simp only [List.get_eq_getElem, List.getElem_map]; rw [← h1, List.get_eq_getElem]
        · simp only [List.get_eq_getElem, List.getElem_map, List.length_map]; rw [← h2, List.get_eq_getElem]
      have he1_m : e.1 ∈ y :: r' := h1 ▸ List.get_mem _ idx
      have he2_m : e.2 ∈ y :: r' := h2 ▸ List.get_mem _ _
      exact hconv0.2 (sw e.1, sw e.2) he_mem (sw z) (hsw_list ▸ List.mem_map_of_mem hz)
        (fun h => hz1 (hsw_inj z hz e.1 he1_m h)) (fun h => hz2 (hsw_inj z hz e.2 he2_m h))
    obtain ⟨ε₀, hε₀, hpert⟩ := q120 (List.nodup_cons.mpr ⟨hy_not_r', hr'_nd⟩) hconv_y0 S.d
    refine ⟨ε₀, hε₀, fun ε hε0 hεlt => ?_⟩
    have hpos_y0 : S.pos0 y = S.pos0 x := by simp [pos0]
    have hfun : (fun z => if z = y then ((S.pos0 y).1 + ε * S.d.1, (S.pos0 y).2 + ε * S.d.2) else S.pos0 z) = S.posε ε := by
      funext z; dsimp only [posε]; rw [hpos_y0]
    exact hfun ▸ hpert ε hε0 hεlt
  let t := q73 hm_pos S.r k
  let t_next : Fin S.m := ⟨(t.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩
  have hkn : (⟨(k.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ : Fin S.m) = q15 hm_pos S.r t_next := by
    apply Fin.ext; dsimp only [q15, t_next, t, q73]
    have h1 : (S.r + (k.val + S.m - S.r % S.m) % S.m) % S.m = k.val := congr_arg Fin.val (q17 hm_pos S.r k)
    rw [Nat.add_mod_mod, ← add_assoc, ← Nat.mod_add_mod (S.r + (k.val + S.m - S.r % S.m) % S.m), h1]
  have hp_val : p_end = if isOuter then S.w t_next else S.w t := by
    dsimp only [p_end, w]; cases isOuter with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [q17]
    | true =>
      simp only [↓reduceIte]
      have hkm : k.val = S.m - 1 := (hisO rfl).2
      have h0 : (⟨0, hm_pos⟩ : Fin S.m) = ⟨(k.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ :=
        Fin.ext (by dsimp only; rw [show k.val + 1 = S.m by omega, Nat.mod_self])
      rw [h0, hkn]
  have hq_val : q_end = if isOuter then S.w t else S.w t_next := by
    dsimp only [q_end, w]; cases isOuter with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hkn]
    | true =>
      simp only [↓reduceIte]
      have hkm : k.val = S.m - 1 := (hisO rfl).2
      have hlast : S.lastIdx = k := Fin.ext hkm.symm
      rw [hlast, q17]
  have hX_t : ∀ i : Fin S.m, i.val ≤ S.a.val → G.Adj x (y.succAbove (S.w i)) := fun i hi => (S.hX_iff i).mpr hi
  have hY_gt : ∀ i : Fin S.m, S.a.val < i.val → G.Adj y (y.succAbove (S.w i)) := fun i hi => (S.hY_iff i).mpr (Or.inl hi)
  dsimp only [sectorMode]
  split_ifs with hlt_a heq_a hya_case hisO1 hlt_m1 hy0_case hisO2
  · dsimp only [q26]
    have ht_lt : t.val < S.a.val := hlt_a
    have ht_le : t.val ≤ S.a.val := by omega
    have htn_le : t_next.val ≤ S.a.val := by
      have ha_lt := S.a.isLt
      dsimp only [t_next]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hxp : G.Adj x (y.succAbove p_end) := by
      rw [hp_val]; cases isOuter <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact hX_t t ht_le; exact hX_t t_next htn_le]
    have hxq : G.Adj x (y.succAbove q_end) := by
      rw [hq_val]; cases isOuter <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact hX_t t_next htn_le; exact hX_t t ht_le]
    refine ⟨⟨by simp only [List.length_cons, List.length_map]; have := hspec.1; omega, List.nodup_cons.mpr ⟨hx_not_r', hr'_nd⟩, fun e he => ?_⟩, 1, zero_lt_one, fun ε _ _ => ?_⟩
    · rw [q8 hr'_h hr'_l] at he
      rcases he with rfl | rfl | hm; exact hxp; exact hxq.symm; exact hmid_adj e hm
    · have heq_pos : ∀ z ∈ x :: r', S.posε ε z = S.pos0 z := fun z hz => by
        dsimp only [posε]
        have hzy : z ≠ y := by rcases List.mem_cons.mp hz with rfl | hz'; exact hxy_ne; exact fun h => hy_not_r' (h ▸ hz')
        rw [if_neg hzy]
      exact ⟨hconv0.1, fun e he z hz hz1 hz2 => by
        have he1 : e.1 ∈ x :: r' := by
          obtain ⟨idx, h1, _⟩ := (q7 (by simp only [List.length_cons, List.length_map]; have := hspec.1; omega) e.1 e.2).mp he
          exact h1 ▸ List.get_mem _ idx
        have he2 : e.2 ∈ x :: r' := by
          obtain ⟨idx, _, h2⟩ := (q7 (by simp only [List.length_cons, List.length_map]; have := hspec.1; omega) e.1 e.2).mp he
          exact h2 ▸ List.get_mem _ _
        rw [heq_pos e.1 he1, heq_pos e.2 he2, heq_pos z hz]; exact hconv0.2 e he z hz hz1 hz2⟩
  · dsimp only [q26]
    have ht_eq : t = S.a := Fin.ext heq_a
    have hyp : G.Adj y (y.succAbove p_end) := by
      rw [hp_val]; cases isOuter <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [ht_eq]; exact hya_case
      · by_cases ham : S.a.val = S.m - 1
        · have htn0 : t_next = ⟨0, hm_pos⟩ := Fin.ext (by dsimp only [t_next]; rw [heq_a, ham, show S.m - 1 + 1 = S.m by omega, Nat.mod_self])
          rw [htn0]; exact (S.ha_last_inY ham).2
        · exact hY_gt t_next (by dsimp only [t_next]; rw [heq_a, Nat.mod_eq_of_lt (by omega)]; omega)
    have hyq : G.Adj y (y.succAbove q_end) := by
      rw [hq_val]; cases isOuter <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases ham : S.a.val = S.m - 1
        · have htn0 : t_next = ⟨0, hm_pos⟩ := Fin.ext (by dsimp only [t_next]; rw [heq_a, ham, show S.m - 1 + 1 = S.m by omega, Nat.mod_self])
          rw [htn0]; exact (S.ha_last_inY ham).2
        · exact hY_gt t_next (by dsimp only [t_next]; rw [heq_a, Nat.mod_eq_of_lt (by omega)]; omega)
      · rw [ht_eq]; exact hya_case
    refine ⟨⟨by simp only [List.length_cons, List.length_map]; have := hspec.1; omega, List.nodup_cons.mpr ⟨hy_not_r', hr'_nd⟩, fun e he => ?_⟩, hkeepY_conv⟩
    rw [q8 hr'_h hr'_l] at he
    rcases he with rfl | rfl | hm; exact hyp; exact hyq.symm; exact hmid_adj e hm
  · dsimp only [q26]
    have ht_eq : t = S.a := Fin.ext heq_a
    have ham : S.a.val < S.m - 1 := by by_contra hge; exact hya_case (S.ha_last_inY (by omega)).1
    have htn_gt : S.a.val < t_next.val := by dsimp only [t_next]; rw [heq_a, Nat.mod_eq_of_lt (by omega)]; omega
    have htn_eq : t_next = ⟨(S.a.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ := Fin.ext (by dsimp only [t_next]; rw [heq_a])
    have hv_out : S.v ∈ D.outer := (hisO hisO1).1
    have hkm : k.val = S.m - 1 := (hisO hisO1).2
    have hrot_a : q15 hm_pos S.r S.a = k := by rw [← ht_eq, q17]
    have hsign := S.hsign_k1_out hya_case hv_out (by rw [hrot_a]; exact hkm)
    have hp_eq : p_end = S.w t_next := by rw [hp_val, hisO1]; simp
    have hq_eq : q_end = S.w S.a := by rw [hq_val, hisO1, ht_eq]; simp
    refine ⟨⟨by simp only [List.length_cons, List.length_map]; have := hspec.1; omega, List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_cons.mp h with h1 | h2; exact hxy_ne h1; exact hx_not_r' h2, List.nodup_cons.mpr ⟨hy_not_r', hr'_nd⟩⟩, fun e he => ?_⟩, ?_⟩
    · rw [q27 hr'_h hr'_l] at he
      rcases he with rfl | rfl | rfl | hm
      · exact hxy
      · rw [hp_eq]; exact hY_gt t_next htn_gt
      · rw [hq_eq]; exact (hX_t S.a le_rfl).symm
      · exact hmid_adj e hm
    · refine q79 hxy_ne hx_not_r' hy_not_r' hr'_nd hr'_h hr'_l hconv0 S.d ?_ ?_
      · rw [S.pos0_x, S.pos0_succ, hp_eq, htn_eq]; exact hsign.2
      · rw [S.pos0_x, S.pos0_succ, hq_eq]; exact hsign.1
  · dsimp only [q26]
    have hisF : isOuter = false := Bool.eq_false_iff.mpr hisO1
    have ht_eq : t = S.a := Fin.ext heq_a
    have ham : S.a.val < S.m - 1 := by by_contra hge; exact hya_case (S.ha_last_inY (by omega)).1
    have htn_gt : S.a.val < t_next.val := by dsimp only [t_next]; rw [heq_a, Nat.mod_eq_of_lt (by omega)]; omega
    have htn_eq : t_next = ⟨(S.a.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ := Fin.ext (by dsimp only [t_next]; rw [heq_a])
    have hrot_a : q15 hm_pos S.r S.a = k := by rw [← ht_eq, q17]
    have hnot_out : ¬ (S.v ∈ D.outer ∧ (q15 hm_pos S.r S.a).val = S.m - 1) := by
      intro ⟨hvo, hkl⟩; have h1 : k.val = S.m - 1 := by rw [← hrot_a]; exact hkl
      have := hisI hisF hvo; omega
    have hsign := S.hsign_k1_in hya_case hnot_out
    have hp_eq : p_end = S.w S.a := by simp [hp_val, hisF, ht_eq]
    have hq_eq : q_end = S.w t_next := by simp [hq_val, hisF]
    refine ⟨⟨by simp only [List.length_cons, List.length_map]; have := hspec.1; omega, List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_cons.mp h with h1 | h2; exact hxy_ne h1.symm; exact hy_not_r' h2, List.nodup_cons.mpr ⟨hx_not_r', hr'_nd⟩⟩, fun e he => ?_⟩, ?_⟩
    · rw [q20 hr'_h hr'_l] at he
      rcases he with rfl | rfl | rfl | hm
      · exact hxy.symm
      · rw [hp_eq]; exact hX_t S.a le_rfl
      · rw [hq_eq]; exact (hY_gt t_next htn_gt).symm
      · exact hmid_adj e hm
    · refine q89 hxy_ne hx_not_r' hy_not_r' hr'_nd hr'_h hr'_l hconv0 S.d ?_ ?_
      · rw [S.pos0_x, S.pos0_succ, hp_eq]; exact hsign.1
      · rw [S.pos0_x, S.pos0_succ, hq_eq, htn_eq]; exact hsign.2
  · dsimp only [q26]
    have ht_gt : S.a.val < t.val := by omega
    have htn_gt : S.a.val < t_next.val := by dsimp only [t_next]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hyp : G.Adj y (y.succAbove p_end) := by
      rw [hp_val]; cases isOuter <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact hY_gt t ht_gt; exact hY_gt t_next htn_gt]
    have hyq : G.Adj y (y.succAbove q_end) := by
      rw [hq_val]; cases isOuter <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact hY_gt t_next htn_gt; exact hY_gt t ht_gt]
    refine ⟨⟨by simp only [List.length_cons, List.length_map]; have := hspec.1; omega, List.nodup_cons.mpr ⟨hy_not_r', hr'_nd⟩, fun e he => ?_⟩, hkeepY_conv⟩
    rw [q8 hr'_h hr'_l] at he
    rcases he with rfl | rfl | hm; exact hyp; exact hyq.symm; exact hmid_adj e hm
  · dsimp only [q26]
    have ht_last : t.val = S.m - 1 := by have := t.isLt; omega
    have ht_gt : S.a.val < t.val := by omega
    have htn0 : t_next = ⟨0, hm_pos⟩ := Fin.ext (by dsimp only [t_next]; rw [ht_last, show S.m - 1 + 1 = S.m by omega, Nat.mod_self])
    have hyp : G.Adj y (y.succAbove p_end) := by
      rw [hp_val]; cases isOuter <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hY_gt t ht_gt
      · rw [htn0]; exact hy0_case
    have hyq : G.Adj y (y.succAbove q_end) := by
      rw [hq_val]; cases isOuter <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [htn0]; exact hy0_case
      · exact hY_gt t ht_gt
    refine ⟨⟨by simp only [List.length_cons, List.length_map]; have := hspec.1; omega, List.nodup_cons.mpr ⟨hy_not_r', hr'_nd⟩, fun e he => ?_⟩, hkeepY_conv⟩
    rw [q8 hr'_h hr'_l] at he
    rcases he with rfl | rfl | hm; exact hyp; exact hyq.symm; exact hmid_adj e hm
  · dsimp only [q26]
    have ht_last : t.val = S.m - 1 := by have := t.isLt; omega
    have ht_eq : t = ⟨S.m - 1, by omega⟩ := Fin.ext ht_last
    have ham : S.a.val < S.m - 1 := by omega
    have htn0 : t_next = ⟨0, hm_pos⟩ := Fin.ext (by dsimp only [t_next]; rw [ht_last, show S.m - 1 + 1 = S.m by omega, Nat.mod_self])
    have hv_out : S.v ∈ D.outer := (hisO hisO2).1
    have hkm : k.val = S.m - 1 := (hisO hisO2).2
    have hrot_last : @q15 S.m hm_pos S.r ⟨S.m - 1, by omega⟩ = k := by rw [← ht_eq, q17]
    have hsign := S.hsign_k2_out ham hy0_case hv_out (by rw [hrot_last]; exact hkm)
    have hp_eq : p_end = S.w ⟨0, hm_pos⟩ := by simp [hp_val, hisO2, htn0]
    have hq_eq : q_end = S.w ⟨S.m - 1, by omega⟩ := by simp [hq_val, hisO2, ht_eq]
    refine ⟨⟨by simp only [List.length_cons, List.length_map]; have := hspec.1; omega, List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_cons.mp h with h1 | h2; exact hxy_ne h1.symm; exact hy_not_r' h2, List.nodup_cons.mpr ⟨hx_not_r', hr'_nd⟩⟩, fun e he => ?_⟩, ?_⟩
    · rw [q20 hr'_h hr'_l] at he
      rcases he with rfl | rfl | rfl | hm
      · exact hxy.symm
      · rw [hp_eq]; exact hX_t ⟨0, hm_pos⟩ (Nat.zero_le _)
      · rw [hq_eq]; exact (hY_gt ⟨S.m - 1, by omega⟩ ham).symm
      · exact hmid_adj e hm
    · refine q89 hxy_ne hx_not_r' hy_not_r' hr'_nd hr'_h hr'_l hconv0 S.d ?_ ?_
      · rw [S.pos0_x, S.pos0_succ, hp_eq]; exact hsign.2
      · rw [S.pos0_x, S.pos0_succ, hq_eq]; exact hsign.1
  · dsimp only [q26]
    have hisF : isOuter = false := Bool.eq_false_iff.mpr hisO2
    have ht_last : t.val = S.m - 1 := by have := t.isLt; omega
    have ht_eq : t = ⟨S.m - 1, by omega⟩ := Fin.ext ht_last
    have ham : S.a.val < S.m - 1 := by omega
    have htn0 : t_next = ⟨0, hm_pos⟩ := Fin.ext (by dsimp only [t_next]; rw [ht_last, show S.m - 1 + 1 = S.m by omega, Nat.mod_self])
    have hrot_last : @q15 S.m hm_pos S.r ⟨S.m - 1, by omega⟩ = k := by rw [← ht_eq, q17]
    have hnot_out : ¬ (S.v ∈ D.outer ∧ (@q15 S.m hm_pos S.r ⟨S.m - 1, by omega⟩).val = S.m - 1) := by
      intro ⟨hvo, hkl⟩; have h1 : k.val = S.m - 1 := by rw [← hrot_last]; exact hkl
      have := hisI hisF hvo; omega
    have hsign := S.hsign_k2_in ham hy0_case hnot_out
    have hp_eq : p_end = S.w ⟨S.m - 1, by omega⟩ := by simp [hp_val, hisF, ht_eq]
    have hq_eq : q_end = S.w ⟨0, hm_pos⟩ := by simp [hq_val, hisF, htn0]
    refine ⟨⟨by simp only [List.length_cons, List.length_map]; have := hspec.1; omega, List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_cons.mp h with h1 | h2; exact hxy_ne h1; exact hx_not_r' h2, List.nodup_cons.mpr ⟨hy_not_r', hr'_nd⟩⟩, fun e he => ?_⟩, ?_⟩
    · rw [q27 hr'_h hr'_l] at he
      rcases he with rfl | rfl | rfl | hm
      · exact hxy
      · rw [hp_eq]; exact hY_gt ⟨S.m - 1, by omega⟩ ham
      · rw [hq_eq]; exact (hX_t ⟨0, hm_pos⟩ (Nat.zero_le _)).symm
      · exact hmid_adj e hm
    · refine q79 hxy_ne hx_not_r' hy_not_r' hr'_nd hr'_h hr'_l hconv0 S.d ?_ ?_
      · rw [S.pos0_x, S.pos0_succ, hp_eq]; exact hsign.1
      · rw [S.pos0_x, S.pos0_succ, hq_eq]; exact hsign.2
lemma surg_cycles_and_convexity (S : q45 h3G hxy h3H D L) :
    q60 G S.outer' ∧ (∀ F ∈ S.inner', q60 G F) ∧
    ∃ ε > 0, Function.Injective (S.posε ε) ∧
      q9 (S.posε ε) S.outer' ∧
      ∀ F ∈ S.inner', q9 (S.posε ε) F := by
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hm3 := S.hm3
  have hm_pos := S.hm_pos
  have hnon_v_face : ∀ (F : List (Fin n)), q60 (q11 G hxy) F → q9 D.pos F → S.v ∉ F →
      q60 G (F.map y.succAbove) ∧ ∀ ε : ℝ, q9 (S.posε ε) (F.map y.succAbove) := by
    intro F hcyc hconv hv_not
    have hm2 : 2 ≤ F.length := by have := hcyc.1; omega
    have hF_cyc : q60 G (F.map y.succAbove) := by
      refine ⟨by rw [List.length_map]; exact hcyc.1, hcyc.2.1.map y.succAbove_right_injective, fun e he => ?_⟩
      obtain ⟨idx, h1, h2⟩ := (q7 (by rw [List.length_map]; exact hm2) e.1 e.2).mp he
      let idx' : Fin F.length := ⟨idx.val, by rw [← List.length_map (f := y.succAbove)]; exact idx.isLt⟩
      let u₁ := F.get idx'
      let u₂ := F.get ⟨(idx'.val + 1) % F.length, Nat.mod_lt _ (by omega)⟩
      have he1 : e.1 = y.succAbove u₁ := by rw [← h1, List.get_eq_getElem, List.getElem_map]; rfl
      have he2 : e.2 = y.succAbove u₂ := by rw [← h2, List.get_eq_getElem, List.getElem_map]; simp [idx', u₂, List.get_eq_getElem]
      have hu1v : u₁ ≠ S.v := fun h => hv_not (h ▸ List.get_mem F idx')
      have hu2v : u₂ ≠ S.v := fun h => hv_not (h ▸ List.get_mem F _)
      have he_mem : (u₁, u₂) ∈ q4 F := (q7 hm2 u₁ u₂).mpr ⟨idx', rfl, rfl⟩
      rw [he1, he2]
      rcases (hcyc.2.2 (u₁, u₂) he_mem).2 with hG | ⟨h1v, _⟩ | ⟨h2v, _⟩
      · exact hG
      · exact absurd h1v hu1v
      · exact absurd h2v hu2v
    have hF_conv : ∀ ε : ℝ, q9 (S.posε ε) (F.map y.succAbove) := fun ε => by
      refine ⟨by rw [List.length_map]; exact hconv.1, fun e he z hz hz1 hz2 => ?_⟩
      obtain ⟨w_z, hw_z, rfl⟩ := List.mem_map.mp hz
      obtain ⟨idx, h1, h2⟩ := (q7 (by rw [List.length_map]; exact hm2) e.1 e.2).mp he
      let idx' : Fin F.length := ⟨idx.val, by rw [← List.length_map (f := y.succAbove)]; exact idx.isLt⟩
      let u₁ := F.get idx'
      let u₂ := F.get ⟨(idx'.val + 1) % F.length, Nat.mod_lt _ (by omega)⟩
      have he1 : e.1 = y.succAbove u₁ := by rw [← h1, List.get_eq_getElem, List.getElem_map]; rfl
      have he2 : e.2 = y.succAbove u₂ := by rw [← h2, List.get_eq_getElem, List.getElem_map]; simp [idx', u₂, List.get_eq_getElem]
      have he_mem : (u₁, u₂) ∈ q4 F := (q7 hm2 u₁ u₂).mpr ⟨idx', rfl, rfl⟩
      have hpos_eq : ∀ u : Fin n, S.posε ε (y.succAbove u) = D.pos u := fun u => by
        dsimp only [posε]; rw [if_neg (Fin.succAbove_ne y u), S.pos0_succ]
      rw [he1, he2, hpos_eq, hpos_eq, hpos_eq]
      exact hconv.2 (u₁, u₂) he_mem w_z hw_z (fun h => hz1 (by rw [he1, h])) (fun h => hz2 (by rw [he2, h]))
    exact ⟨hF_cyc, hF_conv⟩
  have houter_ok : q60 G S.outer' ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → q9 (S.posε ε) S.outer' := by
    dsimp only [outer']
    by_cases hv : S.v ∈ D.outer
    · rw [dif_pos hv]
      have hends := S.rotTail_outer_ends hv
      exact S.surg_v_face_ok D.outer D.outer_cyc D.outer_conv hv true S.lastIdx
        (fun _ => ⟨hv, rfl⟩) (fun h => by cases h) hends.1 hends.2
    · rw [dif_neg hv]
      have h := hnon_v_face D.outer D.outer_cyc D.outer_conv hv
      exact ⟨h.1, 1, zero_lt_one, fun ε _ _ => h.2 ε⟩
  have hinnerMain_ok : ∀ i : Fin D.inner.length,
      q60 G (S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        q9 (S.posε ε) (S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩) := by
    intro i
    have hget : S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩ =
        if hv : S.v ∈ D.inner.get i then
          let k_in := Classical.choose (L.faceOf_surj i hv)
          q26 x y (S.sectorMode false (S.kOfInner k_in))
            (q74 (D.inner.get i) (D.inner_cyc _ (List.get_mem _ i)) (D.inner_conv _ (List.get_mem _ i)) hv)
        else (D.inner.get i).map y.succAbove := by
      simp only [innerMain, List.get_eq_getElem, List.getElem_ofFn]
    rw [hget]
    by_cases hv : S.v ∈ D.inner.get i
    · rw [dif_pos hv]
      let k_in := Classical.choose (L.faceOf_surj i hv)
      have hends := S.rotTail_inner_ends i hv
      exact S.surg_v_face_ok (D.inner.get i) (D.inner_cyc _ (List.get_mem _ i)) (D.inner_conv _ (List.get_mem _ i))
        hv false (S.kOfInner k_in) (fun h => by cases h)
        (fun _ hvo => by
          dsimp only [kOfInner]
          have hk := k_in.isLt
          change k_in.val < (if S.v ∈ D.outer then S.m - 1 else S.m) at hk
          have hnum : (if S.v ∈ D.outer then S.m - 1 else S.m) = S.m - 1 := if_pos hvo
          omega) hends.1 hends.2
    · rw [dif_neg hv]
      have h := hnon_v_face (D.inner.get i) (D.inner_cyc _ (List.get_mem _ i)) (D.inner_conv _ (List.get_mem _ i)) hv
      exact ⟨h.1, 1, zero_lt_one, fun ε _ _ => h.2 ε⟩
  have hextraA_ok : ∀ F ∈ S.extraA, q60 G F ∧ ∀ ε : ℝ, 0 < ε → q9 (S.posε ε) F := by
    intro F hF; dsimp only [extraA] at hF; split_ifs at hF with hya
    · simp only [List.mem_singleton] at hF; subst hF
      have hxwa : G.Adj x (y.succAbove S.wa) := (S.hX_iff S.a).mpr le_rfl
      have hway : y.succAbove S.wa ≠ y := Fin.succAbove_ne y S.wa
      have hxwa_ne : x ≠ y.succAbove S.wa := G.ne_of_adj hxwa
      refine ⟨⟨by simp, by simp [hxy_ne, hxwa_ne, hway], fun e he => ?_⟩, fun ε hε => ?_⟩
      · simp only [q4, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl; exact hxwa; exact hya.symm; exact hxy.symm
      · exact q146 hxy_ne hway S.d (by rw [S.pos0_x, S.pos0_succ]; exact S.hsign_wa hya) hε
    · simp at hF
  have hextra0_ok : ∀ F ∈ S.extra0, q60 G F ∧ ∀ ε : ℝ, 0 < ε → q9 (S.posε ε) F := by
    intro F hF; dsimp only [extra0] at hF; split_ifs at hF with hy0
    · simp only [List.mem_singleton] at hF; subst hF
      have hxw0 : G.Adj x (y.succAbove S.w0) := (S.hX_iff ⟨0, hm_pos⟩).mpr (Nat.zero_le _)
      have hw0y : y.succAbove S.w0 ≠ y := Fin.succAbove_ne y S.w0
      have hxw0_ne : x ≠ y.succAbove S.w0 := G.ne_of_adj hxw0
      refine ⟨⟨by simp, by simp [hxy_ne, hxw0_ne, hw0y.symm], fun e he => ?_⟩, fun ε hε => ?_⟩
      · simp only [q4, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl; exact hxy; exact hy0; exact hxw0.symm
      · exact q147 hxy_ne hw0y S.d (by rw [S.pos0_x, S.pos0_succ]; exact S.hsign_w0 hy0) hε
    · simp at hF
  have hε_inj : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → Function.Injective (S.posε ε) := by
    let U : Set ℝ := ⋂ u ∈ (Finset.univ.erase S.v : Finset (Fin n)),
      {ε : ℝ | ((D.pos S.v).1 + ε * S.d.1, (D.pos S.v).2 + ε * S.d.2) ≠ D.pos u}
    have hU_open : IsOpen U := isOpen_biInter_finset fun u _ => isOpen_ne_fun (by fun_prop) continuous_const
    have h0_U : (0 : ℝ) ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
      intro u huv h
      have h0 : ((D.pos S.v).1 + 0 * S.d.1, (D.pos S.v).2 + 0 * S.d.2) = D.pos S.v := by ext <;> simp
      rw [h0] at h; exact huv (D.pos_inj h.symm)
    obtain ⟨ε₀, hε₀, hsub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
    refine ⟨ε₀, hε₀, fun ε hε0 hεlt z₁ z₂ heq => ?_⟩
    have hεU := hsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεlt)
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true] at hεU
    by_cases h1 : z₁ = y <;> by_cases h2 : z₂ = y
    · exact h1.trans h2.symm
    · exfalso; let u₂ := q14 h2
      have hpos2 : S.posε ε z₂ = D.pos u₂ := by dsimp only [posε, pos0]; rw [if_neg h2, dif_neg h2]
      have hpos1 : S.posε ε z₁ = ((D.pos S.v).1 + ε * S.d.1, (D.pos S.v).2 + ε * S.d.2) := by
        dsimp only [posε]; rw [if_pos h1, S.pos0_x]
      rw [hpos1, hpos2] at heq
      by_cases huv : u₂ = S.v
      · rw [huv] at heq
        have hx1 := congr_arg Prod.fst heq; have hx2 := congr_arg Prod.snd heq; dsimp only at hx1 hx2
        exact S.hd_ne (Prod.ext (by nlinarith) (by nlinarith))
      · exact hεU u₂ huv heq
    · exfalso; let u₁ := q14 h1
      have hpos1 : S.posε ε z₁ = D.pos u₁ := by dsimp only [posε, pos0]; rw [if_neg h1, dif_neg h1]
      have hpos2 : S.posε ε z₂ = ((D.pos S.v).1 + ε * S.d.1, (D.pos S.v).2 + ε * S.d.2) := by
        dsimp only [posε]; rw [if_pos h2, S.pos0_x]
      rw [hpos1, hpos2] at heq
      by_cases huv : u₁ = S.v
      · rw [huv] at heq
        have hx1 := congr_arg Prod.fst heq; have hx2 := congr_arg Prod.snd heq; dsimp only at hx1 hx2
        exact S.hd_ne (Prod.ext (by nlinarith) (by nlinarith))
      · exact hεU u₁ huv heq.symm
    · dsimp only [posε] at heq; rw [if_neg h1, if_neg h2] at heq
      have hpos1 : S.pos0 z₁ = D.pos (q14 h1) := by dsimp only [pos0]; rw [dif_neg h1]
      have hpos2 : S.pos0 z₂ = D.pos (q14 h2) := by dsimp only [pos0]; rw [dif_neg h2]
      rw [hpos1, hpos2] at heq
      have hpeq := D.pos_inj heq
      rw [← q5 h1, ← q5 h2, hpeq]
  obtain ⟨ε_inj, hε_inj_pos, hε_inj_ok⟩ := hε_inj
  obtain ⟨ε_out, hε_out_pos, hε_out_ok⟩ := houter_ok.2
  let ε_in : Fin D.inner.length → ℝ := fun i => Classical.choose (hinnerMain_ok i).2
  have hε_in_pos : ∀ i, 0 < ε_in i := fun i => (Classical.choose_spec (hinnerMain_ok i).2).1
  have hε_in_ok : ∀ i ε, 0 < ε → ε < ε_in i →
      q9 (S.posε ε) (S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩) :=
    fun i => (Classical.choose_spec (hinnerMain_ok i).2).2
  let U_all : Set ℝ := Ioo (-ε_inj) ε_inj ∩ Ioo (-ε_out) ε_out ∩ ⋂ i : Fin D.inner.length, Ioo (-ε_in i) (ε_in i)
  have hU_all_open : IsOpen U_all := (isOpen_Ioo.inter isOpen_Ioo).inter (isOpen_iInter_of_finite fun _ => isOpen_Ioo)
  have h0_U_all : (0 : ℝ) ∈ U_all := by
    refine ⟨⟨⟨by linarith, hε_inj_pos⟩, ⟨by linarith, hε_out_pos⟩⟩, ?_⟩
    simp only [Set.mem_iInter, Set.mem_Ioo]; intro i; exact ⟨by linarith [hε_in_pos i], hε_in_pos i⟩
  obtain ⟨δ_all, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_all_open 0 h0_U_all
  let ε : ℝ := δ_all / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_mem : ε ∈ U_all := hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp only [ε]; linarith)
  refine ⟨houter_ok.1, ?_, ε, hε_pos, hε_inj_ok ε hε_pos hε_mem.1.1.2, hε_out_ok ε hε_pos hε_mem.1.2.2, ?_⟩
  · intro F hF; simp only [inner', List.mem_append] at hF
    rcases hF with (hM | hA) | h0
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hM
      exact (hinnerMain_ok ⟨j.val, by rw [← S.innerMain_len]; exact j.isLt⟩).1
    · exact (hextraA_ok F hA).1
    · exact (hextra0_ok F h0).1
  · intro F hF; simp only [inner', List.mem_append] at hF
    rcases hF with (hM | hA) | h0
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hM
      let i : Fin D.inner.length := ⟨j.val, by rw [← S.innerMain_len]; exact j.isLt⟩
      exact hε_in_ok i ε hε_pos ((Set.mem_iInter.mp hε_mem.2) i).2
    · exact (hextraA_ok F hA).2 ε hε_pos
    · exact (hextra0_ok F h0).2 ε hε_pos
lemma surg_euler_len (S : q45 h3G hxy h3H D L) :
    (S.outer' :: S.inner').length = Module.finrank (ZMod 2) (q58 G) + 1 := by
  have hfr := q127 h3G hxy h3H
  dsimp only at hfr
  let common : Finset (Fin n) := Finset.univ.filter fun u =>
    u ≠ S.v ∧ G.Adj x (y.succAbove u) ∧ G.Adj y (y.succAbove u)
  have hcomm_eq : common = (if S.inYa then {S.wa} else ∅) ∪ (if S.inY0 then {S.w0} else ∅) := by
    ext u; simp only [common, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨huv, hxu, hyu⟩
      have hadjH : (q11 G hxy).Adj S.v u := ⟨huv.symm, Or.inr (Or.inl ⟨rfl, hyu⟩)⟩
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((L.nbrs_mem_iff u).mpr hadjH)
      let i := q73 S.hm_pos S.r k
      have hwi : S.w i = u := by dsimp only [w]; rw [q17, hk]
      have hle : i.val ≤ S.a.val := (S.hX_iff i).mp (by rwa [q17, hk])
      have hyi := (S.hY_iff i).mp (by rwa [q17, hk])
      rcases hyi with hgt | ⟨heq, hya⟩ | ⟨hi0, hy0⟩
      · omega
      · left; rw [if_pos (show S.inYa from hya), Finset.mem_singleton]; dsimp only [wa]; rw [← heq, hwi]
      · right; rw [if_pos (show S.inY0 from hy0), Finset.mem_singleton]
        have : i = ⟨0, S.hm_pos⟩ := Fin.ext hi0; dsimp only [w0]; rw [← this, hwi]
    · rintro (hA | h0)
      · by_cases hya : S.inYa
        · rw [if_pos hya, Finset.mem_singleton] at hA; subst hA
          have hwa_adj : (q11 G hxy).Adj S.v S.wa := (L.nbrs_mem_iff S.wa).mp (List.get_mem _ _)
          exact ⟨((q11 G hxy).ne_of_adj hwa_adj).symm, (S.hX_iff S.a).mpr le_rfl, hya⟩
        · rw [if_neg hya] at hA; simp at hA
      · by_cases hy0 : S.inY0
        · rw [if_pos hy0, Finset.mem_singleton] at h0; subst h0
          have hw0_adj : (q11 G hxy).Adj S.v S.w0 := (L.nbrs_mem_iff S.w0).mp (List.get_mem _ _)
          exact ⟨((q11 G hxy).ne_of_adj hw0_adj).symm, (S.hX_iff ⟨0, S.hm_pos⟩).mpr (Nat.zero_le _), hy0⟩
        · rw [if_neg hy0] at h0; simp at h0
  have hcomm_card : common.card = S.extraA.length + S.extra0.length := by
    rw [hcomm_eq, Finset.card_union_of_disjoint]
    · dsimp only [extraA, extra0]; split_ifs <;> simp
    · rw [Finset.disjoint_left]; intro u h1 h2
      by_cases hya : S.inYa <;> by_cases hy0 : S.inY0 <;> simp [hya, hy0] at h1 h2
      exact S.hwa_ne_w0 (h1.symm.trans h2)
  have hlen_in : S.inner'.length = D.inner.length + S.extraA.length + S.extra0.length := by
    simp only [inner', List.length_append, S.innerMain_len]
  have hDe := D.euler_len
  simp only [List.length_cons] at hDe ⊢
  have hfr' : Module.finrank (ZMod 2) (q58 G) = Module.finrank (ZMod 2) (q58 (q11 G hxy)) + common.card := hfr
  omega
lemma surg_count_inner_split (S : q45 h3G hxy h3H D L) (p q : Fin (n + 1)) :
    (Finset.univ.filter fun j : Fin S.inner'.length => (p, q) ∈ q4 (S.inner'.get j)).card =
    (Finset.univ.filter fun i : Fin D.inner.length =>
      (p, q) ∈ q4 (S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩)).card +
    (if S.inYa ∧ (p, q) ∈ q4 [x, y.succAbove S.wa, y] then 1 else 0) +
    (if S.inY0 ∧ (p, q) ∈ q4 [x, y, y.succAbove S.w0] then 1 else 0) := by
  have hsp1 := q119 (S.innerMain ++ S.extraA) S.extra0 (fun F => (p, q) ∈ q4 F)
  have hsp2 := q119 S.innerMain S.extraA (fun F => (p, q) ∈ q4 F)
  have hsp : (Finset.univ.filter fun j : Fin S.inner'.length => (p, q) ∈ q4 (S.inner'.get j)).card =
      (Finset.univ.filter fun j : Fin S.innerMain.length => (p, q) ∈ q4 (S.innerMain.get j)).card +
      (Finset.univ.filter fun j : Fin S.extraA.length => (p, q) ∈ q4 (S.extraA.get j)).card +
      (Finset.univ.filter fun j : Fin S.extra0.length => (p, q) ∈ q4 (S.extra0.get j)).card :=
    hsp1.trans (congrArg (· + _) hsp2)
  rw [hsp]
  have hM : (Finset.univ.filter fun j : Fin S.innerMain.length => (p, q) ∈ q4 (S.innerMain.get j)).card =
      (Finset.univ.filter fun i : Fin D.inner.length =>
        (p, q) ∈ q4 (S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩)).card := by
    refine Finset.card_bij (fun j _ => (⟨j.val, by rw [← S.innerMain_len]; exact j.isLt⟩ : Fin D.inner.length))
      (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj)
      (fun j₁ _ j₂ _ h => Fin.ext (congr_arg (Fin.val : Fin D.inner.length → ℕ) h))
      (fun i hi => ⟨⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi, Fin.ext rfl⟩)
  have hA : (Finset.univ.filter fun j : Fin S.extraA.length => (p, q) ∈ q4 (S.extraA.get j)).card =
      if S.inYa ∧ (p, q) ∈ q4 [x, y.succAbove S.wa, y] then 1 else 0 := by
    by_cases hya : S.inYa
    · have hAlen : S.extraA.length = 1 := by dsimp only [extraA]; rw [if_pos hya]; rfl
      have hAget : ∀ j : Fin S.extraA.length, S.extraA.get j = [x, y.succAbove S.wa, y] := fun j => by
        have hj0 : j.val = 0 := by omega
        rw [List.get_eq_getElem]; simp only [hj0, extraA, hya, ↓reduceIte, List.getElem_cons_zero]
      by_cases hpq : (p, q) ∈ q4 [x, y.succAbove S.wa, y]
      · rw [if_pos ⟨hya, hpq⟩]
        have h1 : (Finset.univ.filter fun j : Fin S.extraA.length => (p, q) ∈ q4 (S.extraA.get j)) =
            {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          rw [hAget j]; exact ⟨fun _ => by omega, fun _ => hpq⟩
        rw [h1, Finset.card_singleton]
      · rw [if_neg (fun h => hpq h.2), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; rw [hAget j]; exact hpq
    · have hAlen : S.extraA.length = 0 := by dsimp only [extraA]; rw [if_neg hya]; rfl
      rw [if_neg (fun h => hya h.1), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; exfalso; have := j.isLt; omega
  have h0 : (Finset.univ.filter fun j : Fin S.extra0.length => (p, q) ∈ q4 (S.extra0.get j)).card =
      if S.inY0 ∧ (p, q) ∈ q4 [x, y, y.succAbove S.w0] then 1 else 0 := by
    by_cases hy0 : S.inY0
    · have h0len : S.extra0.length = 1 := by dsimp only [extra0]; rw [if_pos hy0]; rfl
      have h0get : ∀ j : Fin S.extra0.length, S.extra0.get j = [x, y, y.succAbove S.w0] := fun j => by
        have hj0 : j.val = 0 := by omega
        rw [List.get_eq_getElem]; simp only [hj0, extra0, hy0, ↓reduceIte, List.getElem_cons_zero]
      by_cases hpq : (p, q) ∈ q4 [x, y, y.succAbove S.w0]
      · rw [if_pos ⟨hy0, hpq⟩]
        have h1 : (Finset.univ.filter fun j : Fin S.extra0.length => (p, q) ∈ q4 (S.extra0.get j)) =
            {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          rw [h0get j]; exact ⟨fun _ => by omega, fun _ => hpq⟩
        rw [h1, Finset.card_singleton]
      · rw [if_neg (fun h => hpq h.2), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; rw [h0get j]; exact hpq
    · have h0len : S.extra0.length = 0 := by dsimp only [extra0]; rw [if_neg hy0]; rfl
      rw [if_neg (fun h => hy0 h.1), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; exfalso; have := j.isLt; omega
  rw [hM, hA, h0]
lemma surg_innerMain_xy_card (S : q45 h3G hxy h3H D L) (p q : Fin (n + 1))
    (hxy_any : p = x ∨ p = y ∨ q = x ∨ q = y) :
    (Finset.univ.filter fun i : Fin D.inner.length =>
      (p, q) ∈ q4 (S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩)).card =
    (Finset.univ.filter fun k : Fin S.numInner =>
      (p, q) ∈ q4 (S.innerMain.get ⟨(L.faceOf k).val, by rw [S.innerMain_len]; exact (L.faceOf k).isLt⟩)).card := by
  have hxv : y.succAbove S.v = x := q5 (G.ne_of_adj hxy)
  have hmem_v : ∀ i : Fin D.inner.length,
      (p, q) ∈ q4 (S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩) → S.v ∈ D.inner.get i := by
    intro i hmem; by_contra hv_not
    rw [S.innerMain_get_of_not_mem i hv_not] at hmem
    exact q42 hxv (D.inner.get i) (by have := (D.inner_cyc _ (List.get_mem _ i)).1; omega) hv_not p q hxy_any hmem
  refine Finset.card_bij (fun i hi => Classical.choose (L.faceOf_surj i (hmem_v i (Finset.mem_filter.mp hi).2)))
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hfk := Classical.choose_spec (L.faceOf_surj i (hmem_v i hi))
      simpa [hfk] using hi)
    (fun i₁ hi₁ i₂ hi₂ h => by
      have h1 := Classical.choose_spec (L.faceOf_surj i₁ (hmem_v i₁ (Finset.mem_filter.mp hi₁).2))
      have h2 := Classical.choose_spec (L.faceOf_surj i₂ (hmem_v i₂ (Finset.mem_filter.mp hi₂).2))
      rw [← h1, ← h2, h])
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨L.faceOf k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, ?_⟩
      exact L.faceOf_inj (Classical.choose_spec (L.faceOf_surj (L.faceOf k) (hmem_v (L.faceOf k) hk))))
lemma extraA_edges_iff (S : q45 h3G hxy h3H D L) (p q : Fin (n + 1)) :
    (p, q) ∈ q4 [x, y.succAbove S.wa, y] ↔
    (p = x ∧ q = y.succAbove S.wa) ∨ (p = y.succAbove S.wa ∧ q = y) ∨ (p = y ∧ q = x) := by
  simp [q4, Prod.ext_iff]
lemma extra0_edges_iff (S : q45 h3G hxy h3H D L) (p q : Fin (n + 1)) :
    (p, q) ∈ q4 [x, y, y.succAbove S.w0] ↔
    (p = x ∧ q = y) ∨ (p = y ∧ q = y.succAbove S.w0) ∨ (p = y.succAbove S.w0 ∧ q = x) := by
  simp [q4, Prod.ext_iff]
lemma surg_count_xy (S : q45 h3G hxy h3H D L) :
    (Finset.univ.filter fun j : Fin S.inner'.length => (x, y) ∈ q4 (S.inner'.get j)).card =
      (if (y, x) ∈ q4 S.outer' then 0 else 1) ∧
    (Finset.univ.filter fun j : Fin S.inner'.length => (y, x) ∈ q4 (S.inner'.get j)).card =
      (if (x, y) ∈ q4 S.outer' then 0 else 1) := by
  have hm3 := S.hm3; have hm_pos := S.hm_pos; have hxy_ne := G.ne_of_adj hxy
  have hm_def : S.m = L.nbrs.length := rfl
  have hxv : y.succAbove S.v = x := q5 hxy_ne
  constructor
  · rw [S.surg_count_inner_split x y, S.surg_innerMain_xy_card x y (Or.inl rfl)]
    have hA0 : ¬ (S.inYa ∧ (x, y) ∈ q4 [x, y.succAbove S.wa, y]) := by
      rintro ⟨_, h⟩; rw [S.extraA_edges_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.succAbove_ne y S.wa h2.symm
      · exact S.hxwa_ne h1
      · exact hxy_ne h1
    have h01 : (S.inY0 ∧ (x, y) ∈ q4 [x, y, y.succAbove S.w0]) ↔ S.inY0 := by rw [S.extra0_edges_iff]; simp
    let k₂ : Fin S.m := q15 hm_pos S.r ⟨S.m - 1, by omega⟩
    have hfilt : ∀ k : Fin S.numInner,
        (x, y) ∈ q4 (S.innerMain.get ⟨(L.faceOf k).val, by rw [S.innerMain_len]; exact (L.faceOf k).isLt⟩) ↔
        k.val = k₂.val ∧ (S.a.val < S.m - 1 ∧ ¬ S.inY0) := by
      intro k; rw [(S.innerMain_faceOf_edges k).2.1]
      let k_m := S.kOfInner k
      have hkm_k2 : (q73 hm_pos S.r k_m).val = S.m - 1 ↔ k.val = k₂.val := by
        constructor
        · intro h; have : q73 hm_pos S.r k_m = ⟨S.m - 1, by omega⟩ := Fin.ext h
          have h2 : k_m = k₂ := by dsimp only [k₂]; rw [← this, q17]
          exact congr_arg Fin.val h2
        · intro h; have : k_m = k₂ := Fin.ext h
          dsimp only [k₂] at this; rw [this, q22]
      change S.sectorMode false k_m = FaceMode.expandXY ↔ _
      dsimp only [sectorMode]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h1 h2 h3 h4 h5
      · simp only [false_iff, not_and]; intro hk; rw [← hkm_k2] at hk; omega
      · simp only [false_iff, not_and]; intro hk ha; rw [← hkm_k2] at hk; omega
      · simp only [false_iff, not_and]; intro hk ha; rw [← hkm_k2] at hk; omega
      · simp only [false_iff, not_and]; intro hk; rw [← hkm_k2] at hk; omega
      · simp only [false_iff, not_and]; intro _ _ hny; exact hny h5
      · simp only [true_iff]; exact ⟨hkm_k2.mp (by have := (q73 hm_pos S.r k_m).isLt; omega), by omega, h5⟩
    have hM_card := q54 _ k₂ _ hfilt
    have hout_yx : (y, x) ∈ q4 S.outer' ↔ S.v ∈ D.outer ∧ k₂.val = S.m - 1 ∧ S.a.val < S.m - 1 ∧ ¬ S.inY0 := by
      by_cases hvo : S.v ∈ D.outer
      · rw [(S.outer_edges_of_mem hvo).2.2.1]
        have hiff_k2 : (q73 hm_pos S.r S.lastIdx).val = S.m - 1 ↔ k₂.val = S.m - 1 := by
          constructor
          · intro h; have : q73 hm_pos S.r S.lastIdx = ⟨S.m - 1, by omega⟩ := Fin.ext h
            have h2 : S.lastIdx = k₂ := by dsimp only [k₂]; rw [← this, q17]
            exact (congr_arg Fin.val h2).symm
          · intro h; have : k₂ = S.lastIdx := Fin.ext h
            dsimp only [k₂] at this; rw [← this, q22]
        dsimp only [sectorMode]; simp only [↓reduceIte]
        split_ifs with h1 h2 h3 h4 h5
        · simp only [hvo, true_and, false_iff, not_and]; intro hk; rw [← hiff_k2] at hk; omega
        · simp only [hvo, true_and, false_iff, not_and]; intro hk ha; rw [← hiff_k2] at hk; omega
        · simp only [hvo, true_and, false_iff, not_and]; intro hk ha; rw [← hiff_k2] at hk; omega
        · simp only [hvo, true_and, false_iff, not_and]; intro hk; rw [← hiff_k2] at hk; omega
        · simp only [hvo, true_and, false_iff, not_and]; intro _ _ hny; exact hny h5
        · simp only [hvo, true_and, true_iff]; exact ⟨hiff_k2.mp (by have := (q73 hm_pos S.r S.lastIdx).isLt; omega), by omega, h5⟩
      · have hout : S.outer' = D.outer.map y.succAbove := dif_neg hvo
        rw [hout]
        exact ⟨fun h => absurd h (q42 hxv D.outer (by have := D.outer_cyc.1; omega) hvo y x (Or.inr (Or.inl rfl))), fun h => absurd h.1 hvo⟩
    rw [hM_card, if_neg hA0, show (if S.inY0 ∧ (x, y) ∈ q4 [x, y, y.succAbove S.w0] then 1 else 0) = if S.inY0 then 1 else 0 from by simp [h01]]
    by_cases hyx : (y, x) ∈ q4 S.outer'
    · rw [if_pos hyx]; rw [hout_yx] at hyx
      have hkn : ¬ k₂.val < S.numInner := by dsimp only [numInner]; rw [if_pos hyx.1]; omega
      rw [if_neg (fun h => hkn h.1), if_neg hyx.2.2.2]
    · rw [if_neg hyx]; rw [hout_yx] at hyx
      by_cases hy0 : S.inY0
      · rw [if_pos hy0, if_neg (fun h => h.2.2 hy0)]
      · rw [if_neg hy0]
        have ham : S.a.val < S.m - 1 := by by_contra hge; exact hy0 (S.ha_last_inY (by omega)).2
        have hk_lt : k₂.val < S.numInner := by
          dsimp only [numInner]; split_ifs with hvo
          · have hne : k₂.val ≠ S.m - 1 := fun h => hyx ⟨hvo, h, ham, hy0⟩; have hlt := k₂.isLt; omega
          · exact k₂.isLt
        rw [if_pos ⟨hk_lt, ham, hy0⟩]
  · rw [S.surg_count_inner_split y x, S.surg_innerMain_xy_card y x (Or.inr (Or.inl rfl))]
    have h0_no : ¬ (S.inY0 ∧ (y, x) ∈ q4 [x, y, y.succAbove S.w0]) := by
      rintro ⟨_, h⟩; rw [S.extra0_edges_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hxy_ne h1.symm
      · exact S.hxw0_ne h2
      · exact Fin.succAbove_ne y S.w0 h1.symm
    have hA1 : (S.inYa ∧ (y, x) ∈ q4 [x, y.succAbove S.wa, y]) ↔ S.inYa := by rw [S.extraA_edges_iff]; simp
    let k₁ : Fin S.m := q15 hm_pos S.r S.a
    have hfilt : ∀ k : Fin S.numInner,
        (y, x) ∈ q4 (S.innerMain.get ⟨(L.faceOf k).val, by rw [S.innerMain_len]; exact (L.faceOf k).isLt⟩) ↔
        k.val = k₁.val ∧ ¬ S.inYa := by
      intro k; rw [(S.innerMain_faceOf_edges k).2.2.1]
      let k_m := S.kOfInner k
      have hkm_k1 : (q73 hm_pos S.r k_m).val = S.a.val ↔ k.val = k₁.val := by
        constructor
        · intro h; have : q73 hm_pos S.r k_m = S.a := Fin.ext h
          have h2 : k_m = k₁ := by dsimp only [k₁]; rw [← this, q17]
          exact congr_arg Fin.val h2
        · intro h; have : k_m = k₁ := Fin.ext h
          dsimp only [k₁] at this; rw [this, q22]
      change S.sectorMode false k_m = FaceMode.expandYX ↔ _
      dsimp only [sectorMode]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h1 h2 h3 h4 h5
      · simp only [false_iff, not_and]; intro hk; rw [← hkm_k1] at hk; omega
      · simp only [false_iff, not_and]; intro _ hny; exact hny h3
      · simp only [true_iff]; exact ⟨hkm_k1.mp h2, h3⟩
      · simp only [false_iff, not_and]; intro hk; rw [← hkm_k1] at hk; omega
      · simp only [false_iff, not_and]; intro hk; rw [← hkm_k1] at hk; omega
      · simp only [false_iff, not_and]; intro hk; rw [← hkm_k1] at hk; omega
    have hM_card := q54 _ k₁ _ hfilt
    have hout_xy : (x, y) ∈ q4 S.outer' ↔ S.v ∈ D.outer ∧ k₁.val = S.m - 1 ∧ ¬ S.inYa := by
      by_cases hvo : S.v ∈ D.outer
      · rw [(S.outer_edges_of_mem hvo).2.1]
        have hiff_k1 : (q73 hm_pos S.r S.lastIdx).val = S.a.val ↔ k₁.val = S.m - 1 := by
          constructor
          · intro h; have : q73 hm_pos S.r S.lastIdx = S.a := Fin.ext h
            have h2 : S.lastIdx = k₁ := by dsimp only [k₁]; rw [← this, q17]
            exact (congr_arg Fin.val h2).symm
          · intro h; have : k₁ = S.lastIdx := Fin.ext h
            dsimp only [k₁] at this; rw [← this, q22]
        dsimp only [sectorMode]; simp only [↓reduceIte]
        split_ifs with h1 h2 h3 h4 h5
        · simp only [hvo, true_and, false_iff, not_and]; intro hk; rw [← hiff_k1] at hk; omega
        · simp only [hvo, true_and, false_iff, not_and]; intro _ hny; exact hny h3
        · simp only [hvo, true_and, true_iff]; exact ⟨hiff_k1.mp h2, h3⟩
        · simp only [hvo, true_and, false_iff, not_and]; intro hk; rw [← hiff_k1] at hk; omega
        · simp only [hvo, true_and, false_iff, not_and]; intro hk; rw [← hiff_k1] at hk; omega
        · simp only [hvo, true_and, false_iff, not_and]; intro hk; rw [← hiff_k1] at hk; omega
      · have hout : S.outer' = D.outer.map y.succAbove := dif_neg hvo
        rw [hout]
        exact ⟨fun h => absurd h (q42 hxv D.outer (by have := D.outer_cyc.1; omega) hvo x y (Or.inl rfl)), fun h => absurd h.1 hvo⟩
    rw [hM_card, if_neg h0_no, show (if S.inYa ∧ (y, x) ∈ q4 [x, y.succAbove S.wa, y] then 1 else 0) = if S.inYa then 1 else 0 from by simp [hA1]]
    by_cases hxy_out : (x, y) ∈ q4 S.outer'
    · rw [if_pos hxy_out]; rw [hout_xy] at hxy_out
      have hkn : ¬ k₁.val < S.numInner := by dsimp only [numInner]; rw [if_pos hxy_out.1]; have := k₁.isLt; omega
      rw [if_neg (fun h => hkn h.1), if_neg hxy_out.2.2]
    · rw [if_neg hxy_out]; rw [hout_xy] at hxy_out
      by_cases hya : S.inYa
      · rw [if_pos hya, if_neg (fun h => h.2 hya)]
      · rw [if_neg hya]
        have hk_lt : k₁.val < S.numInner := by
          dsimp only [numInner]; split_ifs with hvo
          · have hne : k₁.val ≠ S.m - 1 := fun h => hxy_out ⟨hvo, h, hya⟩; have hlt := k₁.isLt; omega
          · exact k₁.isLt
        rw [if_pos ⟨hk_lt, hya⟩]
lemma surg_count_x_spoke (S : q45 h3G hxy h3H D L) {u : Fin n} (huv : u ≠ S.v)
    (hxu : G.Adj x (y.succAbove u)) :
    (Finset.univ.filter fun j : Fin S.inner'.length => (x, y.succAbove u) ∈ q4 (S.inner'.get j)).card =
      (if (y.succAbove u, x) ∈ q4 S.outer' then 0 else 1) ∧
    (Finset.univ.filter fun j : Fin S.inner'.length => (y.succAbove u, x) ∈ q4 (S.inner'.get j)).card =
      (if (x, y.succAbove u) ∈ q4 S.outer' then 0 else 1) := by
  have hm3 := S.hm3; have hm_pos := S.hm_pos; have hxy_ne := G.ne_of_adj hxy
  have hm_def : S.m = L.nbrs.length := rfl
  have hxv : y.succAbove S.v = x := q5 hxy_ne
  have hux_ne : y.succAbove u ≠ x := fun h => huv (y.succAbove_right_injective (h.trans hxv.symm))
  have hadjH : (q11 G hxy).Adj S.v u := ⟨huv.symm, Or.inl (by rw [hxv]; exact hxu)⟩
  obtain ⟨k₀, hk₀⟩ := List.mem_iff_get.mp ((L.nbrs_mem_iff u).mpr hadjH)
  let i₀ := q73 hm_pos S.r k₀
  have hwi₀ : S.w i₀ = u := by dsimp only [w]; rw [q17, hk₀]
  have hi₀_le : i₀.val ≤ S.a.val := (S.hX_iff i₀).mp (by rw [q17, hk₀]; exact hxu)
  constructor
  · rw [S.surg_count_inner_split x (y.succAbove u), S.surg_innerMain_xy_card x (y.succAbove u) (Or.inl rfl)]
    have h0_no : ¬ (S.inY0 ∧ (x, y.succAbove u) ∈ q4 [x, y, y.succAbove S.w0]) := by
      rintro ⟨_, h⟩; rw [S.extra0_edges_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.succAbove_ne y u h2
      · exact hxy_ne h1
      · exact S.hxw0_ne h1
    have hA_iff : (S.inYa ∧ (x, y.succAbove u) ∈ q4 [x, y.succAbove S.wa, y]) ↔ S.inYa ∧ i₀ = S.a := by
      rw [S.extraA_edges_iff]
      constructor
      · rintro ⟨hya, ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · have huwa : u = S.wa := y.succAbove_right_injective h2
          have hk_eq : k₀ = q15 hm_pos S.r S.a := List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans huwa)
          exact ⟨hya, by dsimp only [i₀]; rw [hk_eq, q22]⟩
        · exact absurd h1 S.hxwa_ne
        · exact absurd h1 hxy_ne
      · rintro ⟨hya, heq⟩; refine ⟨hya, Or.inl ⟨rfl, ?_⟩⟩; dsimp only [wa]; rw [← heq, hwi₀]
    have hfilt : ∀ k : Fin S.numInner,
        (x, y.succAbove u) ∈ q4 (S.innerMain.get ⟨(L.faceOf k).val, by rw [S.innerMain_len]; exact (L.faceOf k).isLt⟩) ↔
        k.val = k₀.val ∧ (i₀.val < S.a.val ∨ (i₀ = S.a ∧ ¬ S.inYa)) := by
      intro k; rw [(S.innerMain_faceOf_edges k).2.2.2.1 u huv]
      let k_m := S.kOfInner k
      have huk_iff : u = L.nbrs.get k_m ↔ k.val = k₀.val :=
        ⟨fun h => congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (h.symm.trans hk₀.symm)),
         fun h => by have : k_m = k₀ := Fin.ext h; rw [this, hk₀]⟩
      rw [huk_iff]
      constructor
      · rintro ⟨hk_eq, hmode⟩
        have hkm0 : S.kOfInner k = k₀ := Fin.ext hk_eq; rw [hkm0] at hmode; refine ⟨hk_eq, ?_⟩
        dsimp only [sectorMode] at hmode; simp only [Bool.false_eq_true, ↓reduceIte] at hmode
        split_ifs at hmode with h1 h2 h3
        · exact Or.inl h1
        · simp at hmode
        · exact Or.inr ⟨Fin.ext h2, h3⟩
        all_goals omega
      · rintro ⟨hk_eq, hcond⟩
        have hkm0 : S.kOfInner k = k₀ := Fin.ext hk_eq; refine ⟨hk_eq, ?_⟩; rw [hkm0]; dsimp only [sectorMode]
        rcases hcond with hlt | ⟨heq, hnya⟩
        · rw [if_pos hlt]; left; rfl
        · rw [if_neg (by omega), if_pos (congr_arg Fin.val heq), if_neg hnya]; simp
    have hM_card := q54 _ k₀ _ hfilt
    have hout_ux : (y.succAbove u, x) ∈ q4 S.outer' ↔
        S.v ∈ D.outer ∧ k₀.val = S.m - 1 ∧ (i₀.val < S.a.val ∨ (i₀ = S.a ∧ ¬ S.inYa)) := by
      by_cases hvo : S.v ∈ D.outer
      · rw [(S.outer_edges_of_mem hvo).2.2.2.2.1 u huv]
        have huk_iff : u = L.nbrs.get S.lastIdx ↔ k₀.val = S.m - 1 :=
          ⟨fun h => congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans h)),
           fun h => by have : k₀ = S.lastIdx := Fin.ext h; rw [← this, hk₀]⟩
        rw [huk_iff]
        constructor
        · rintro ⟨hk_eq, hmode⟩
          have hkl : S.lastIdx = k₀ := Fin.ext hk_eq.symm
          rw [hkl] at hmode; refine ⟨hvo, hk_eq, ?_⟩; dsimp only [sectorMode] at hmode; simp only [↓reduceIte] at hmode
          split_ifs at hmode with h1 h2 h3
          · exact Or.inl h1
          · simp at hmode
          · exact Or.inr ⟨Fin.ext h2, h3⟩
          all_goals omega
        · rintro ⟨_, hk_eq, hcond⟩
          have hkl : S.lastIdx = k₀ := Fin.ext hk_eq.symm
          refine ⟨hk_eq, ?_⟩; rw [hkl]; dsimp only [sectorMode]
          rcases hcond with hlt | ⟨heq, hnya⟩
          · rw [if_pos hlt]; left; rfl
          · rw [if_neg (by omega), if_pos (congr_arg Fin.val heq), if_neg hnya]; simp
      · have hout : S.outer' = D.outer.map y.succAbove := dif_neg hvo
        rw [hout]
        exact ⟨fun h => absurd h (q42 hxv D.outer (by have := D.outer_cyc.1; omega) hvo _ x (Or.inr (Or.inr (Or.inl rfl)))), fun h => absurd h.1 hvo⟩
    rw [hM_card, if_neg h0_no, show (if S.inYa ∧ (x, y.succAbove u) ∈ q4 [x, y.succAbove S.wa, y] then 1 else 0) = if S.inYa ∧ i₀ = S.a then 1 else 0 from by simp [hA_iff]]
    by_cases hux_out : (y.succAbove u, x) ∈ q4 S.outer'
    · rw [if_pos hux_out]; rw [hout_ux] at hux_out
      have hkn : ¬ k₀.val < S.numInner := by dsimp only [numInner]; rw [if_pos hux_out.1]; omega
      have hnotA : ¬ (S.inYa ∧ i₀ = S.a) := by
        rintro ⟨hya, heq⟩; rcases hux_out.2.2 with hlt | ⟨_, hnya⟩; rw [heq] at hlt; exact lt_irrefl _ hlt; exact hnya hya
      rw [if_neg (fun h => hkn h.1), if_neg hnotA]
    · rw [if_neg hux_out]; rw [hout_ux] at hux_out
      by_cases hAi : S.inYa ∧ i₀ = S.a
      · rw [if_pos hAi, if_neg (fun h => by rcases h.2 with hlt | ⟨_, hnya⟩; rw [hAi.2] at hlt; exact lt_irrefl _ hlt; exact hnya hAi.1)]
      · rw [if_neg hAi]
        have hcond : i₀.val < S.a.val ∨ (i₀ = S.a ∧ ¬ S.inYa) := by
          by_cases heq : i₀.val = S.a.val
          · exact Or.inr ⟨Fin.ext heq, fun hya => hAi ⟨hya, Fin.ext heq⟩⟩
          · exact Or.inl (by omega)
        have hk_lt : k₀.val < S.numInner := by
          dsimp only [numInner]; split_ifs with hvo
          · have hne : k₀.val ≠ S.m - 1 := fun h => hux_out ⟨hvo, h, hcond⟩; have := k₀.isLt; omega
          · exact k₀.isLt
        rw [if_pos ⟨hk_lt, hcond⟩]
  ·
    let k_prev : Fin S.m := ⟨(k₀.val + S.m - 1) % S.m, Nat.mod_lt _ hm_pos⟩
    let i_prev : Fin S.m := ⟨(i₀.val + S.m - 1) % S.m, Nat.mod_lt _ hm_pos⟩
    have hkp_next : (k_prev.val + 1) % S.m = k₀.val := q136 hm_pos k₀
    have hrot_ip : q15 hm_pos S.r i_prev = k_prev := q168 hm_pos S.r k₀
    have hinv_kp : q73 hm_pos S.r k_prev = i_prev := by rw [← hrot_ip, q22]
    rw [S.surg_count_inner_split (y.succAbove u) x, S.surg_innerMain_xy_card (y.succAbove u) x (Or.inr (Or.inr (Or.inl rfl)))]
    have hA_no : ¬ (S.inYa ∧ (y.succAbove u, x) ∈ q4 [x, y.succAbove S.wa, y]) := by
      rintro ⟨_, h⟩; rw [S.extraA_edges_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hux_ne h1
      · exact hxy_ne h2
      · exact Fin.succAbove_ne y u h1
    have h0_iff : (S.inY0 ∧ (y.succAbove u, x) ∈ q4 [x, y, y.succAbove S.w0]) ↔ S.inY0 ∧ i₀.val = 0 := by
      rw [S.extra0_edges_iff]
      constructor
      · rintro ⟨hy0, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact absurd h1 hux_ne
        · exact absurd h1 (Fin.succAbove_ne y u)
        · have huw0 : u = S.w0 := y.succAbove_right_injective h1
          have hk_eq : k₀ = q15 hm_pos S.r ⟨0, hm_pos⟩ := List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans huw0)
          exact ⟨hy0, by dsimp only [i₀]; rw [hk_eq, q22]⟩
      · rintro ⟨hy0, hi0⟩
        refine ⟨hy0, Or.inr (Or.inr ⟨?_, rfl⟩)⟩
        have hi_eq : i₀ = ⟨0, hm_pos⟩ := Fin.ext hi0; dsimp only [w0]; rw [← hi_eq, hwi₀]
    have hfilt : ∀ k : Fin S.numInner,
        (y.succAbove u, x) ∈ q4 (S.innerMain.get ⟨(L.faceOf k).val, by rw [S.innerMain_len]; exact (L.faceOf k).isLt⟩) ↔
        k.val = k_prev.val ∧ (i₀.val ≠ 0 ∨ ¬ S.inY0) := by
      intro k; rw [(S.innerMain_faceOf_edges k).2.2.2.2.1 u huv]
      let k_m := S.kOfInner k
      have huk_iff : u = L.nbrs.get ⟨(k_m.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ ↔ k.val = k_prev.val := by
        constructor
        · intro h
          change k_m.val = k_prev.val
          have hnext := congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (h.symm.trans hk₀.symm))
          dsimp only at hnext; have hkm_lt := k_m.isLt
          by_cases h1 : k_m.val = S.m - 1
          · have hk00 : k₀.val = 0 := by rw [← hnext, h1, show S.m - 1 + 1 = S.m by omega, Nat.mod_self]
            dsimp only [k_prev]; rw [hk00, zero_add, Nat.mod_eq_of_lt (by omega)]; exact h1
          · rw [Nat.mod_eq_of_lt (by omega)] at hnext
            dsimp only [k_prev]; rw [← hnext, show k_m.val + 1 + S.m - 1 = k_m.val + S.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hkm_lt]
        · intro h
          have : (⟨(k_m.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ : Fin S.m) = k₀ := Fin.ext (by dsimp only [k_m, kOfInner]; rw [h]; exact hkp_next)
          rw [this, hk₀]
      rw [huk_iff]
      constructor
      · rintro ⟨hk_eq, hmode⟩
        have hkm_p : S.kOfInner k = k_prev := Fin.ext hk_eq; rw [hkm_p] at hmode; refine ⟨hk_eq, ?_⟩
        dsimp only [sectorMode] at hmode; rw [hinv_kp] at hmode
        by_cases hi0 : i₀.val = 0
        · right; intro hy0
          have hip_last : i_prev.val = S.m - 1 := by dsimp only [i_prev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hip_last] at hmode; have ha_lt := S.a.isLt
          by_cases ham : S.a.val = S.m - 1
          · rw [if_neg (by omega), if_pos ham.symm, if_pos (S.ha_last_inY ham).1] at hmode; simp at hmode
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hy0] at hmode; simp at hmode
        · exact Or.inl hi0
      · rintro ⟨hk_eq, hcond⟩
        have hkm_p : S.kOfInner k = k_prev := Fin.ext hk_eq; refine ⟨hk_eq, ?_⟩; rw [hkm_p]; dsimp only [sectorMode]; rw [hinv_kp]
        by_cases hi0 : i₀.val = 0
        · have hny0 : ¬ S.inY0 := hcond.resolve_left (not_not.mpr hi0)
          have ha_lt := S.a.isLt
          have ham : S.a.val < S.m - 1 := by by_contra hge; exact hny0 (S.ha_last_inY (by omega)).2
          have hip_last : i_prev.val = S.m - 1 := by dsimp only [i_prev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hip_last, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hny0]; simp
        · have hip_lt : i_prev.val < S.a.val := by
            dsimp only [i_prev]; rw [show i₀.val + S.m - 1 = (i₀.val - 1) + S.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i₀.isLt; omega)]; omega
          rw [if_pos hip_lt]; left; rfl
    have hM_card := q54 _ k_prev _ hfilt
    have hout_xu : (x, y.succAbove u) ∈ q4 S.outer' ↔
        S.v ∈ D.outer ∧ k_prev.val = S.m - 1 ∧ (i₀.val ≠ 0 ∨ ¬ S.inY0) := by
      by_cases hvo : S.v ∈ D.outer
      · rw [(S.outer_edges_of_mem hvo).2.2.2.1 u huv]
        have huk_iff : u = L.nbrs.get ⟨0, hm_pos⟩ ↔ k_prev.val = S.m - 1 := by
          constructor
          · intro h; have hk00 := congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans h))
            dsimp only [k_prev]; rw [hk00, zero_add, Nat.mod_eq_of_lt (by omega)]
          · intro h; have hk00 : k₀.val = 0 := by rw [← hkp_next, h, show S.m - 1 + 1 = S.m by omega, Nat.mod_self]
            have : (⟨0, hm_pos⟩ : Fin S.m) = k₀ := Fin.ext hk00.symm; rw [this, hk₀]
        rw [huk_iff]
        constructor
        · rintro ⟨hk_eq, hmode⟩
          have hkl : S.lastIdx = k_prev := Fin.ext hk_eq.symm
          rw [hkl] at hmode; refine ⟨hvo, hk_eq, ?_⟩; dsimp only [sectorMode] at hmode; rw [hinv_kp] at hmode
          by_cases hi0 : i₀.val = 0
          · right; intro hy0
            have hip_last : i_prev.val = S.m - 1 := by dsimp only [i_prev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hip_last] at hmode; have ha_lt := S.a.isLt
            by_cases ham : S.a.val = S.m - 1
            · rw [if_neg (by omega), if_pos ham.symm, if_pos (S.ha_last_inY ham).1] at hmode; simp at hmode
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hy0] at hmode; simp at hmode
          · exact Or.inl hi0
        · rintro ⟨_, hk_eq, hcond⟩
          have hkl : S.lastIdx = k_prev := Fin.ext hk_eq.symm
          refine ⟨hk_eq, ?_⟩; rw [hkl]; dsimp only [sectorMode]; rw [hinv_kp]
          by_cases hi0 : i₀.val = 0
          · have hny0 : ¬ S.inY0 := hcond.resolve_left (not_not.mpr hi0)
            have ha_lt := S.a.isLt
            have ham : S.a.val < S.m - 1 := by by_contra hge; exact hny0 (S.ha_last_inY (by omega)).2
            have hip_last : i_prev.val = S.m - 1 := by dsimp only [i_prev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hip_last, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hny0]; simp
          · have hip_lt : i_prev.val < S.a.val := by
              dsimp only [i_prev]; rw [show i₀.val + S.m - 1 = (i₀.val - 1) + S.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i₀.isLt; omega)]; omega
            rw [if_pos hip_lt]; left; rfl
      · have hout : S.outer' = D.outer.map y.succAbove := dif_neg hvo
        rw [hout]
        exact ⟨fun h => absurd h (q42 hxv D.outer (by have := D.outer_cyc.1; omega) hvo x _ (Or.inl rfl)), fun h => absurd h.1 hvo⟩
    rw [hM_card, if_neg hA_no, show (if S.inY0 ∧ (y.succAbove u, x) ∈ q4 [x, y, y.succAbove S.w0] then 1 else 0) = if S.inY0 ∧ i₀.val = 0 then 1 else 0 from by simp [h0_iff]]
    by_cases hxu_out : (x, y.succAbove u) ∈ q4 S.outer'
    · rw [if_pos hxu_out]; rw [hout_xu] at hxu_out
      have hkn : ¬ k_prev.val < S.numInner := by dsimp only [numInner]; rw [if_pos hxu_out.1]; omega
      have hnot0 : ¬ (S.inY0 ∧ i₀.val = 0) := by
        rintro ⟨hy0, hi0⟩; rcases hxu_out.2.2 with hne | hny0; exact hne hi0; exact hny0 hy0
      rw [if_neg (fun h => hkn h.1), if_neg hnot0]
    · rw [if_neg hxu_out]; rw [hout_xu] at hxu_out
      by_cases h0i : S.inY0 ∧ i₀.val = 0
      · rw [if_pos h0i, if_neg (fun h => by rcases h.2 with hne | hny0; exact hne h0i.2; exact hny0 h0i.1)]
      · rw [if_neg h0i]
        have hcond : i₀.val ≠ 0 ∨ ¬ S.inY0 := by
          by_cases hi0 : i₀.val = 0; exact Or.inr (fun hy0 => h0i ⟨hy0, hi0⟩); exact Or.inl hi0
        have hk_lt : k_prev.val < S.numInner := by
          dsimp only [numInner]; split_ifs with hvo
          · have hne : k_prev.val ≠ S.m - 1 := fun h => hxu_out ⟨hvo, h, hcond⟩; have := k_prev.isLt; omega
          · exact k_prev.isLt
        rw [if_pos ⟨hk_lt, hcond⟩]
lemma surg_count_y_spoke (S : q45 h3G hxy h3H D L) {u : Fin n} (huv : u ≠ S.v)
    (hyu : G.Adj y (y.succAbove u)) :
    (Finset.univ.filter fun j : Fin S.inner'.length => (y, y.succAbove u) ∈ q4 (S.inner'.get j)).card =
      (if (y.succAbove u, y) ∈ q4 S.outer' then 0 else 1) ∧
    (Finset.univ.filter fun j : Fin S.inner'.length => (y.succAbove u, y) ∈ q4 (S.inner'.get j)).card =
      (if (y, y.succAbove u) ∈ q4 S.outer' then 0 else 1) := by
  have hm3 := S.hm3; have hm_pos := S.hm_pos; have hxy_ne := G.ne_of_adj hxy
  have hm_def : S.m = L.nbrs.length := rfl
  have hxv : y.succAbove S.v = x := q5 hxy_ne
  have hux_ne : y.succAbove u ≠ x := fun h => huv (y.succAbove_right_injective (h.trans hxv.symm))
  have hadjH : (q11 G hxy).Adj S.v u := ⟨huv.symm, Or.inr (Or.inl ⟨rfl, hyu⟩)⟩
  obtain ⟨k₀, hk₀⟩ := List.mem_iff_get.mp ((L.nbrs_mem_iff u).mpr hadjH)
  let i₀ := q73 hm_pos S.r k₀
  have hwi₀ : S.w i₀ = u := by dsimp only [w]; rw [q17, hk₀]
  have hi₀_y := (S.hY_iff i₀).mp (by rw [q17, hk₀]; exact hyu)
  have ha1 := S.ha1
  constructor
  · rw [S.surg_count_inner_split y (y.succAbove u), S.surg_innerMain_xy_card y (y.succAbove u) (Or.inr (Or.inl rfl))]
    have hA_no : ¬ (S.inYa ∧ (y, y.succAbove u) ∈ q4 [x, y.succAbove S.wa, y]) := by
      rintro ⟨_, h⟩; rw [S.extraA_edges_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxy_ne h1.symm
      · exact Fin.succAbove_ne y S.wa h1.symm
      · exact hux_ne h2
    have h0_iff : (S.inY0 ∧ (y, y.succAbove u) ∈ q4 [x, y, y.succAbove S.w0]) ↔ S.inY0 ∧ i₀.val = 0 := by
      rw [S.extra0_edges_iff]
      constructor
      · rintro ⟨hy0, ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩⟩
        · exact absurd h1.symm hxy_ne
        · have huw0 : u = S.w0 := y.succAbove_right_injective h2
          have hk_eq : k₀ = q15 hm_pos S.r ⟨0, hm_pos⟩ := List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans huw0)
          exact ⟨hy0, by dsimp only [i₀]; rw [hk_eq, q22]⟩
        · exact absurd h1.symm (Fin.succAbove_ne y S.w0)
      · rintro ⟨hy0, hi0⟩
        refine ⟨hy0, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
        have hi_eq : i₀ = ⟨0, hm_pos⟩ := Fin.ext hi0; dsimp only [w0]; rw [← hi_eq, hwi₀]
    have hfilt : ∀ k : Fin S.numInner,
        (y, y.succAbove u) ∈ q4 (S.innerMain.get ⟨(L.faceOf k).val, by rw [S.innerMain_len]; exact (L.faceOf k).isLt⟩) ↔
        k.val = k₀.val ∧ (S.a.val < i₀.val ∨ (i₀ = S.a ∧ S.inYa)) := by
      intro k; rw [(S.innerMain_faceOf_edges k).2.2.2.2.2.1 u huv]
      let k_m := S.kOfInner k
      have huk_iff : u = L.nbrs.get k_m ↔ k.val = k₀.val :=
        ⟨fun h => congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (h.symm.trans hk₀.symm)),
         fun h => by have : k_m = k₀ := Fin.ext h; rw [this, hk₀]⟩
      rw [huk_iff]
      constructor
      · rintro ⟨hk_eq, hmode⟩
        have hkm0 : S.kOfInner k = k₀ := Fin.ext hk_eq; rw [hkm0] at hmode; refine ⟨hk_eq, ?_⟩
        dsimp only [sectorMode] at hmode; simp only [Bool.false_eq_true, ↓reduceIte] at hmode
        split_ifs at hmode with h1 h2 h3 h4 h5
        · simp at hmode
        · exact Or.inr ⟨Fin.ext h2, h3⟩
        · simp at hmode
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · rintro ⟨hk_eq, hcond⟩
        have hkm0 : S.kOfInner k = k₀ := Fin.ext hk_eq; refine ⟨hk_eq, ?_⟩; rw [hkm0]; dsimp only [sectorMode]
        rcases hcond with hgt | ⟨heq, hya⟩
        · rw [if_neg (by omega), if_neg (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
        · rw [if_neg (by omega), if_pos (congr_arg Fin.val heq), if_pos hya]; left; rfl
    have hM_card := q54 _ k₀ _ hfilt
    have hout_uy : (y.succAbove u, y) ∈ q4 S.outer' ↔
        S.v ∈ D.outer ∧ k₀.val = S.m - 1 ∧ (S.a.val < i₀.val ∨ (i₀ = S.a ∧ S.inYa)) := by
      by_cases hvo : S.v ∈ D.outer
      · rw [(S.outer_edges_of_mem hvo).2.2.2.2.2.2 u huv]
        have huk_iff : u = L.nbrs.get S.lastIdx ↔ k₀.val = S.m - 1 :=
          ⟨fun h => congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans h)),
           fun h => by have : k₀ = S.lastIdx := Fin.ext h; rw [← this, hk₀]⟩
        rw [huk_iff]
        constructor
        · rintro ⟨hk_eq, hmode⟩
          have hkl : S.lastIdx = k₀ := Fin.ext hk_eq.symm
          rw [hkl] at hmode; refine ⟨hvo, hk_eq, ?_⟩; dsimp only [sectorMode] at hmode; simp only [↓reduceIte] at hmode
          split_ifs at hmode with h1 h2 h3 h4 h5
          · simp at hmode
          · exact Or.inr ⟨Fin.ext h2, h3⟩
          · simp at hmode
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
        · rintro ⟨_, hk_eq, hcond⟩
          have hkl : S.lastIdx = k₀ := Fin.ext hk_eq.symm
          refine ⟨hk_eq, ?_⟩; rw [hkl]; dsimp only [sectorMode]
          rcases hcond with hgt | ⟨heq, hya⟩
          · rw [if_neg (by omega), if_neg (by omega)]; simp only [↓reduceIte]; split_ifs <;> simp
          · rw [if_neg (by omega), if_pos (congr_arg Fin.val heq), if_pos hya]; left; rfl
      · have hout : S.outer' = D.outer.map y.succAbove := dif_neg hvo
        rw [hout]
        exact ⟨fun h => absurd h (q42 hxv D.outer (by have := D.outer_cyc.1; omega) hvo _ y (Or.inr (Or.inr (Or.inr rfl)))), fun h => absurd h.1 hvo⟩
    rw [hM_card, if_neg hA_no, show (if S.inY0 ∧ (y, y.succAbove u) ∈ q4 [x, y, y.succAbove S.w0] then 1 else 0) = if S.inY0 ∧ i₀.val = 0 then 1 else 0 from by simp [h0_iff]]
    by_cases huy_out : (y.succAbove u, y) ∈ q4 S.outer'
    · rw [if_pos huy_out]; rw [hout_uy] at huy_out
      have hkn : ¬ k₀.val < S.numInner := by dsimp only [numInner]; rw [if_pos huy_out.1]; omega
      have hnot0 : ¬ (S.inY0 ∧ i₀.val = 0) := by
        rintro ⟨_, hi0⟩; rcases huy_out.2.2 with hgt | ⟨heq, _⟩; omega; have := congr_arg Fin.val heq; omega
      rw [if_neg (fun h => hkn h.1), if_neg hnot0]
    · rw [if_neg huy_out]; rw [hout_uy] at huy_out
      by_cases h0i : S.inY0 ∧ i₀.val = 0
      · rw [if_pos h0i, if_neg (fun h => by rcases h.2 with hgt | ⟨heq, _⟩; omega; have := congr_arg Fin.val heq; omega)]
      · rw [if_neg h0i]
        have hcond : S.a.val < i₀.val ∨ (i₀ = S.a ∧ S.inYa) := by
          rcases hi₀_y with hgt | ⟨heq, hya⟩ | ⟨hi0, hy0⟩
          · exact Or.inl hgt
          · exact Or.inr ⟨heq, hya⟩
          · exact absurd ⟨hy0, hi0⟩ h0i
        have hk_lt : k₀.val < S.numInner := by
          dsimp only [numInner]; split_ifs with hvo
          · have hne : k₀.val ≠ S.m - 1 := fun h => huy_out ⟨hvo, h, hcond⟩; have := k₀.isLt; omega
          · exact k₀.isLt
        rw [if_pos ⟨hk_lt, hcond⟩]
  ·
    let k_prev : Fin S.m := ⟨(k₀.val + S.m - 1) % S.m, Nat.mod_lt _ hm_pos⟩
    let i_prev : Fin S.m := ⟨(i₀.val + S.m - 1) % S.m, Nat.mod_lt _ hm_pos⟩
    have hkp_next : (k_prev.val + 1) % S.m = k₀.val := q136 hm_pos k₀
    have hrot_ip : q15 hm_pos S.r i_prev = k_prev := q168 hm_pos S.r k₀
    have hinv_kp : q73 hm_pos S.r k_prev = i_prev := by rw [← hrot_ip, q22]
    rw [S.surg_count_inner_split (y.succAbove u) y, S.surg_innerMain_xy_card (y.succAbove u) y (Or.inr (Or.inr (Or.inr rfl)))]
    have h0_no : ¬ (S.inY0 ∧ (y.succAbove u, y) ∈ q4 [x, y, y.succAbove S.w0]) := by
      rintro ⟨_, h⟩; rw [S.extra0_edges_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hux_ne h1
      · exact Fin.succAbove_ne y u h1
      · exact hxy_ne h2.symm
    have hA_iff : (S.inYa ∧ (y.succAbove u, y) ∈ q4 [x, y.succAbove S.wa, y]) ↔ S.inYa ∧ i₀ = S.a := by
      rw [S.extraA_edges_iff]
      constructor
      · rintro ⟨hya, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact absurd h1 hux_ne
        · have huwa : u = S.wa := y.succAbove_right_injective h1
          have hk_eq : k₀ = q15 hm_pos S.r S.a := List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans huwa)
          exact ⟨hya, by dsimp only [i₀]; rw [hk_eq, q22]⟩
        · exact absurd h1 (Fin.succAbove_ne y u)
      · rintro ⟨hya, heq⟩; refine ⟨hya, Or.inr (Or.inl ⟨?_, rfl⟩)⟩; dsimp only [wa]; rw [← heq, hwi₀]
    have hfilt : ∀ k : Fin S.numInner,
        (y.succAbove u, y) ∈ q4 (S.innerMain.get ⟨(L.faceOf k).val, by rw [S.innerMain_len]; exact (L.faceOf k).isLt⟩) ↔
        k.val = k_prev.val ∧ (S.a.val < i₀.val ∨ (i₀.val = 0 ∧ S.inY0)) := by
      intro k; rw [(S.innerMain_faceOf_edges k).2.2.2.2.2.2 u huv]
      let k_m := S.kOfInner k
      have huk_iff : u = L.nbrs.get ⟨(k_m.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ ↔ k.val = k_prev.val := by
        constructor
        · intro h
          change k_m.val = k_prev.val
          have hnext := congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (h.symm.trans hk₀.symm))
          dsimp only at hnext; have hkm_lt := k_m.isLt
          by_cases h1 : k_m.val = S.m - 1
          · have hk00 : k₀.val = 0 := by rw [← hnext, h1, show S.m - 1 + 1 = S.m by omega, Nat.mod_self]
            dsimp only [k_prev]; rw [hk00, zero_add, Nat.mod_eq_of_lt (by omega)]; exact h1
          · rw [Nat.mod_eq_of_lt (by omega)] at hnext
            dsimp only [k_prev]; rw [← hnext, show k_m.val + 1 + S.m - 1 = k_m.val + S.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hkm_lt]
        · intro h
          have : (⟨(k_m.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ : Fin S.m) = k₀ := Fin.ext (by dsimp only [k_m, kOfInner]; rw [h]; exact hkp_next)
          rw [this, hk₀]
      rw [huk_iff]
      constructor
      · rintro ⟨hk_eq, hmode⟩
        have hkm_p : S.kOfInner k = k_prev := Fin.ext hk_eq; rw [hkm_p] at hmode; refine ⟨hk_eq, ?_⟩
        dsimp only [sectorMode] at hmode; rw [hinv_kp] at hmode
        rcases hi₀_y with hgt | ⟨heq, _⟩ | ⟨hi0, hy0⟩
        · exact Or.inl hgt
        · exfalso
          have ha_lt := S.a.isLt
          have hip_lt : i_prev.val < S.a.val := by
            dsimp only [i_prev]; rw [congr_arg Fin.val heq, show S.a.val + S.m - 1 = (S.a.val - 1) + S.m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          rw [if_pos hip_lt] at hmode; simp at hmode
        · exact Or.inr ⟨hi0, hy0⟩
      · rintro ⟨hk_eq, hcond⟩
        have hkm_p : S.kOfInner k = k_prev := Fin.ext hk_eq; refine ⟨hk_eq, ?_⟩; rw [hkm_p]; dsimp only [sectorMode]; rw [hinv_kp]
        rcases hcond with hgt | ⟨hi0, hy0⟩
        · have hip_ge : S.a.val ≤ i_prev.val := by
            dsimp only [i_prev]; rw [show i₀.val + S.m - 1 = (i₀.val - 1) + S.m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := i₀.isLt; omega)]; omega
          have hip_lt : i_prev.val < S.m - 1 := by
            dsimp only [i_prev]; rw [show i₀.val + S.m - 1 = (i₀.val - 1) + S.m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := i₀.isLt; omega)]; have := i₀.isLt; omega
          rw [if_neg (by omega)]
          by_cases heq : i_prev.val = S.a.val
          · rw [if_pos heq]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
          · rw [if_neg heq, if_pos hip_lt]; left; rfl
        · have hip_last : i_prev.val = S.m - 1 := by dsimp only [i_prev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          have ha_lt := S.a.isLt
          rw [hip_last]
          by_cases ham : S.a.val = S.m - 1
          · rw [if_neg (by omega), if_pos ham.symm, if_pos (S.ha_last_inY ham).1]; left; rfl
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hy0]; left; rfl
    have hM_card := q54 _ k_prev _ hfilt
    have hout_yu : (y, y.succAbove u) ∈ q4 S.outer' ↔
        S.v ∈ D.outer ∧ k_prev.val = S.m - 1 ∧ (S.a.val < i₀.val ∨ (i₀.val = 0 ∧ S.inY0)) := by
      by_cases hvo : S.v ∈ D.outer
      · rw [(S.outer_edges_of_mem hvo).2.2.2.2.2.1 u huv]
        have huk_iff : u = L.nbrs.get ⟨0, hm_pos⟩ ↔ k_prev.val = S.m - 1 := by
          constructor
          · intro h; have hk00 := congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans h))
            dsimp only [k_prev]; rw [hk00, zero_add, Nat.mod_eq_of_lt (by omega)]
          · intro h; have hk00 : k₀.val = 0 := by rw [← hkp_next, h, show S.m - 1 + 1 = S.m by omega, Nat.mod_self]
            have : (⟨0, hm_pos⟩ : Fin S.m) = k₀ := Fin.ext hk00.symm; rw [this, hk₀]
        rw [huk_iff]
        constructor
        · rintro ⟨hk_eq, hmode⟩
          have hkl : S.lastIdx = k_prev := Fin.ext hk_eq.symm
          rw [hkl] at hmode; refine ⟨hvo, hk_eq, ?_⟩; dsimp only [sectorMode] at hmode; rw [hinv_kp] at hmode
          rcases hi₀_y with hgt | ⟨heq, _⟩ | ⟨hi0, hy0⟩
          · exact Or.inl hgt
          · exfalso
            have ha_lt := S.a.isLt
            have hip_lt : i_prev.val < S.a.val := by
              dsimp only [i_prev]; rw [congr_arg Fin.val heq, show S.a.val + S.m - 1 = (S.a.val - 1) + S.m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            rw [if_pos hip_lt] at hmode; simp at hmode
          · exact Or.inr ⟨hi0, hy0⟩
        · rintro ⟨_, hk_eq, hcond⟩
          have hkl : S.lastIdx = k_prev := Fin.ext hk_eq.symm
          refine ⟨hk_eq, ?_⟩; rw [hkl]; dsimp only [sectorMode]; rw [hinv_kp]
          rcases hcond with hgt | ⟨hi0, hy0⟩
          · have hip_ge : S.a.val ≤ i_prev.val := by
              dsimp only [i_prev]; rw [show i₀.val + S.m - 1 = (i₀.val - 1) + S.m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by have := i₀.isLt; omega)]; omega
            have hip_lt : i_prev.val < S.m - 1 := by
              dsimp only [i_prev]; rw [show i₀.val + S.m - 1 = (i₀.val - 1) + S.m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by have := i₀.isLt; omega)]; have := i₀.isLt; omega
            rw [if_neg (by omega)]
            by_cases heq : i_prev.val = S.a.val
            · rw [if_pos heq]; simp only [↓reduceIte]; split_ifs <;> simp
            · rw [if_neg heq, if_pos hip_lt]; left; rfl
          · have hip_last : i_prev.val = S.m - 1 := by dsimp only [i_prev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
            have ha_lt := S.a.isLt
            rw [hip_last]
            by_cases ham : S.a.val = S.m - 1
            · rw [if_neg (by omega), if_pos ham.symm, if_pos (S.ha_last_inY ham).1]; left; rfl
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hy0]; left; rfl
      · have hout : S.outer' = D.outer.map y.succAbove := dif_neg hvo
        rw [hout]
        exact ⟨fun h => absurd h (q42 hxv D.outer (by have := D.outer_cyc.1; omega) hvo y _ (Or.inr (Or.inl rfl))), fun h => absurd h.1 hvo⟩
    rw [hM_card, if_neg h0_no, show (if S.inYa ∧ (y.succAbove u, y) ∈ q4 [x, y.succAbove S.wa, y] then 1 else 0) = if S.inYa ∧ i₀ = S.a then 1 else 0 from by simp [hA_iff]]
    by_cases hyu_out : (y, y.succAbove u) ∈ q4 S.outer'
    · rw [if_pos hyu_out]; rw [hout_yu] at hyu_out
      have hkn : ¬ k_prev.val < S.numInner := by dsimp only [numInner]; rw [if_pos hyu_out.1]; omega
      have hnotA : ¬ (S.inYa ∧ i₀ = S.a) := by
        rintro ⟨_, heq⟩; rcases hyu_out.2.2 with hgt | ⟨hi0, _⟩; rw [heq] at hgt; exact lt_irrefl _ hgt; rw [heq] at hi0; omega
      rw [if_neg (fun h => hkn h.1), if_neg hnotA]
    · rw [if_neg hyu_out]; rw [hout_yu] at hyu_out
      by_cases hAi : S.inYa ∧ i₀ = S.a
      · rw [if_pos hAi, if_neg (fun h => by rcases h.2 with hgt | ⟨hi0, _⟩; rw [hAi.2] at hgt; exact lt_irrefl _ hgt; rw [hAi.2] at hi0; omega)]
      · rw [if_neg hAi]
        have hcond : S.a.val < i₀.val ∨ (i₀.val = 0 ∧ S.inY0) := by
          rcases hi₀_y with hgt | ⟨heq, hya⟩ | ⟨hi0, hy0⟩
          · exact Or.inl hgt
          · exact absurd ⟨hya, heq⟩ hAi
          · exact Or.inr ⟨hi0, hy0⟩
        have hk_lt : k_prev.val < S.numInner := by
          dsimp only [numInner]; split_ifs with hvo
          · have hne : k_prev.val ≠ S.m - 1 := fun h => hyu_out ⟨hvo, h, hcond⟩; have := k_prev.isLt; omega
          · exact k_prev.isLt
        rw [if_pos ⟨hk_lt, hcond⟩]
lemma surg_count_all (S : q45 h3G hxy h3H D L) (p q : Fin (n + 1)) (hpq : G.Adj p q) :
    (Finset.univ.filter fun j : Fin S.inner'.length => (p, q) ∈ q4 (S.inner'.get j)).card =
    if (q, p) ∈ q4 S.outer' then 0 else 1 := by
  have hxv : y.succAbove S.v = x := q5 (G.ne_of_adj hxy)
  by_cases hpx : p = x
  · subst hpx
    by_cases hqy : q = y
    · subst hqy; exact S.surg_count_xy.1
    · let u := q14 hqy
      have hu : y.succAbove u = q := q5 hqy
      have huv : u ≠ S.v := fun h => (G.ne_of_adj hpq).symm (by rw [← hu, h, hxv])
      rw [← hu]; exact (S.surg_count_x_spoke huv (hu.symm ▸ hpq)).1
  · by_cases hpy : p = y
    · rcases hpy.symm with rfl
      by_cases hqx : q = x
      · rcases hqx.symm with rfl; exact S.surg_count_xy.2
      · have hqy : q ≠ y := (G.ne_of_adj hpq).symm
        let u := q14 hqy
        have hu : y.succAbove u = q := q5 hqy
        have huv : u ≠ S.v := fun h => hqx (by rw [← hu, h, hxv])
        rw [← hu]; exact (S.surg_count_y_spoke huv (hu.symm ▸ hpq)).1
    · let u := q14 hpy
      have hu : y.succAbove u = p := q5 hpy
      have huv : u ≠ S.v := fun h => hpx (by rw [← hu, h, hxv])
      by_cases hqx : q = x
      · subst hqx; rw [← hu]; exact (S.surg_count_x_spoke huv (hu.symm ▸ hpq.symm)).2
      · by_cases hqy : q = y
        · subst hqy; rw [← hu]; exact (S.surg_count_y_spoke huv (hu.symm ▸ hpq.symm)).2
        ·
          let u₂ := q14 hqy
          have hu₂ : y.succAbove u₂ = q := q5 hqy
          have hu₂v : u₂ ≠ S.v := fun h => hqx (by rw [← hu₂, h, hxv])
          have hadjH : (q11 G hxy).Adj u u₂ :=
            ⟨fun h => G.ne_of_adj hpq (by rw [← hu, ← hu₂, h]), Or.inl (by rw [hu, hu₂]; exact hpq)⟩
          rw [S.surg_count_inner_split p q]
          have hA_no : ¬ (S.inYa ∧ (p, q) ∈ q4 [x, y.succAbove S.wa, y]) := by
            rintro ⟨_, h⟩; rw [S.extraA_edges_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩; exact hpx h1; exact hqy h2; exact hpy h1
          have h0_no : ¬ (S.inY0 ∧ (p, q) ∈ q4 [x, y, y.succAbove S.w0]) := by
            rintro ⟨_, h⟩; rw [S.extra0_edges_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩; exact hpx h1; exact hpy h1; exact hqx h2
          rw [if_neg hA_no, if_neg h0_no, add_zero, add_zero]
          have hface_iff : ∀ i : Fin D.inner.length,
              (p, q) ∈ q4 (S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩) ↔
              (u, u₂) ∈ q4 (D.inner.get i) := by
            intro i
            by_cases hvi : S.v ∈ D.inner.get i
            · obtain ⟨k, hk⟩ := L.faceOf_surj i hvi
              rw [← hk, ← hu, ← hu₂]; exact (S.innerMain_faceOf_edges k).1 u u₂ huv hu₂v
            · rw [S.innerMain_get_of_not_mem i hvi, ← hu, ← hu₂]
              exact q51 y _ (by have := (D.inner_cyc _ (List.get_mem _ i)).1; omega) u u₂
          have hout_iff : (q, p) ∈ q4 S.outer' ↔ (u₂, u) ∈ q4 D.outer := by
            rw [← hu, ← hu₂]
            by_cases hvo : S.v ∈ D.outer
            · exact (S.outer_edges_of_mem hvo).1 u₂ u hu₂v huv
            · have hout : S.outer' = D.outer.map y.succAbove := dif_neg hvo
              rw [hout]; exact q51 y _ (by have := D.outer_cyc.1; omega) u₂ u
          have hfilt_eq : (Finset.univ.filter fun i : Fin D.inner.length =>
              (p, q) ∈ q4 (S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩)) =
              (Finset.univ.filter fun i : Fin D.inner.length => (u, u₂) ∈ q4 (D.inner.get i)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hface_iff i
          rw [hfilt_eq]
          by_cases h21 : (u₂, u) ∈ q4 D.outer
          · rw [if_pos (hout_iff.mpr h21)]; exact (D.edge_outer u₂ u h21).2.2
          · rw [if_neg (fun h => h21 (hout_iff.mp h))]
            by_cases h12 : (u, u₂) ∈ q4 D.outer
            · exact (D.edge_outer u u₂ h12).2.1
            · exact D.edge_inner u u₂ hadjH h12 h21
lemma surg_dual_conn (S : q45 h3G hxy h3H D L) : q117 G (S.outer' :: S.inner') := by
  have hm3 := S.hm3; have hm_pos := S.hm_pos; have hxy_ne := G.ne_of_adj hxy
  have hm_def : S.m = L.nbrs.length := rfl
  have hxv : y.succAbove S.v = x := q5 hxy_ne
  let F_H := D.outer :: D.inner
  let F_G := S.outer' :: S.inner'
  have hlen_FG : F_G.length = D.inner.length + S.extraA.length + S.extra0.length + 1 := by
    simp only [F_G, inner', List.length_cons, List.length_append, S.innerMain_len]
  let ι : Fin F_H.length → Fin F_G.length := fun i => ⟨i.val, by
    have hi := i.isLt; simp only [F_H, List.length_cons] at hi; omega⟩
  have hFG_0 : F_G.get (ι ⟨0, by simp [F_H]⟩) = S.outer' := rfl
  have hFG_succ : ∀ i : Fin D.inner.length,
      F_G.get (ι ⟨i.val + 1, by simp [F_H]⟩) = S.innerMain.get ⟨i.val, by rw [S.innerMain_len]; exact i.isLt⟩ := by
    intro i; simp only [F_G, inner', ι, List.get_eq_getElem, List.getElem_cons_succ]
    rw [List.getElem_append_left (by rw [List.length_append, S.innerMain_len]; have := i.isLt; omega),
        List.getElem_append_left (by rw [S.innerMain_len]; exact i.isLt)]
  let secIdx (k : Fin S.m) : Fin F_H.length :=
    if hk : k.val < S.numInner then ⟨(L.faceOf ⟨k.val, hk⟩).val + 1, by simp [F_H]⟩
    else ⟨0, by simp [F_H]⟩
  have hsec_outer : ∀ k : Fin S.m, ¬ k.val < S.numInner → S.v ∈ D.outer ∧ k.val = S.m - 1 := by
    intro k hge; dsimp only [numInner] at hge
    by_cases hvo : S.v ∈ D.outer
    · rw [if_pos hvo] at hge; exact ⟨hvo, by have := k.isLt; omega⟩
    · rw [if_neg hvo] at hge; exact absurd k.isLt hge
  have hfaceAdj_symm : ∀ {i j : Fin F_G.length}, q88 G F_G i j → q88 G F_G j i :=
    fun ⟨e, h1, h2⟩ => ⟨e, h2, h1⟩
  have hfaceAdj_of_mem : ∀ {i j : Fin F_G.length} {p q : Fin (n + 1)},
      G.Adj p q → ((p, q) ∈ q4 (F_G.get i) ∨ (q, p) ∈ q4 (F_G.get i)) →
      ((p, q) ∈ q4 (F_G.get j) ∨ (q, p) ∈ q4 (F_G.get j)) → q88 G F_G i j := by
    intro i j p q hadj hA hB
    refine ⟨q47 hadj, ?_, ?_⟩
    · dsimp only [q31, q47]
      by_cases hlt : p < q
      · rw [dif_pos hlt, if_pos hA]; exact one_ne_zero
      · rw [dif_neg hlt, if_pos hA.symm]; exact one_ne_zero
    · dsimp only [q31, q47]
      by_cases hlt : p < q
      · rw [dif_pos hlt, if_pos hB]; exact one_ne_zero
      · rw [dif_neg hlt, if_pos hB.symm]; exact one_ne_zero
  have hsec_start_x : ∀ k : Fin S.m,
      (∀ b : Bool, S.sectorMode b k = FaceMode.keepX ∨ (b = false ∧ S.sectorMode b k = FaceMode.expandYX) ∨ (b = true ∧ S.sectorMode b k = FaceMode.expandXY)) →
      (x, y.succAbove (L.nbrs.get k)) ∈ q4 (F_G.get (ι (secIdx k))) ∨
      (y.succAbove (L.nbrs.get k), x) ∈ q4 (F_G.get (ι (secIdx k))) := by
    intro k hm_ok
    have huv : L.nbrs.get k ≠ S.v := ((q11 G hxy).ne_of_adj ((L.nbrs_mem_iff _).mp (List.get_mem _ k))).symm
    by_cases hk : k.val < S.numInner
    · dsimp only [secIdx]; rw [dif_pos hk, hFG_succ]; left
      refine (S.innerMain_faceOf_edges ⟨k.val, hk⟩).2.2.2.1 (L.nbrs.get k) huv |>.mpr ⟨rfl, ?_⟩
      rcases hm_ok false with h | ⟨_, h⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h; cases h
    · obtain ⟨hvo, hkl⟩ := hsec_outer k hk
      dsimp only [secIdx]; rw [dif_neg hk, hFG_0]; right
      have hlast : S.lastIdx = k := Fin.ext hkl.symm
      refine (S.outer_edges_of_mem hvo).2.2.2.2.1 (L.nbrs.get k) huv |>.mpr ⟨by rw [hlast], ?_⟩
      rw [hlast]; rcases hm_ok true with h | ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; cases h; exact Or.inr h
  have hsec_end_x : ∀ k : Fin S.m,
      (∀ b : Bool, S.sectorMode b k = FaceMode.keepX ∨ (b = false ∧ S.sectorMode b k = FaceMode.expandXY) ∨ (b = true ∧ S.sectorMode b k = FaceMode.expandYX)) →
      let u := L.nbrs.get ⟨(k.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩
      (x, y.succAbove u) ∈ q4 (F_G.get (ι (secIdx k))) ∨
      (y.succAbove u, x) ∈ q4 (F_G.get (ι (secIdx k))) := by
    intro k hm_ok u
    have huv : u ≠ S.v := ((q11 G hxy).ne_of_adj ((L.nbrs_mem_iff _).mp (List.get_mem _ _))).symm
    by_cases hk : k.val < S.numInner
    · dsimp only [secIdx]; rw [dif_pos hk, hFG_succ]; right
      refine (S.innerMain_faceOf_edges ⟨k.val, hk⟩).2.2.2.2.1 u huv |>.mpr ⟨rfl, ?_⟩
      rcases hm_ok false with h | ⟨_, h⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h; cases h
    · obtain ⟨hvo, hkl⟩ := hsec_outer k hk
      dsimp only [secIdx]; rw [dif_neg hk, hFG_0]; left
      have hlast : S.lastIdx = k := Fin.ext hkl.symm
      have h0_eq : (⟨0, hm_pos⟩ : Fin S.m) = ⟨(k.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ :=
        Fin.ext (by dsimp only; rw [hkl, show S.m - 1 + 1 = S.m by omega, Nat.mod_self])
      refine (S.outer_edges_of_mem hvo).2.2.2.1 u huv |>.mpr ⟨by dsimp only [u]; rw [h0_eq], ?_⟩
      rw [hlast]; rcases hm_ok true with h | ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; cases h; exact Or.inr h
  have hsec_start_y : ∀ k : Fin S.m,
      (∀ b : Bool, S.sectorMode b k = FaceMode.keepY ∨ (b = false ∧ S.sectorMode b k = FaceMode.expandXY) ∨ (b = true ∧ S.sectorMode b k = FaceMode.expandYX)) →
      (y, y.succAbove (L.nbrs.get k)) ∈ q4 (F_G.get (ι (secIdx k))) ∨
      (y.succAbove (L.nbrs.get k), y) ∈ q4 (F_G.get (ι (secIdx k))) := by
    intro k hm_ok
    have huv : L.nbrs.get k ≠ S.v := ((q11 G hxy).ne_of_adj ((L.nbrs_mem_iff _).mp (List.get_mem _ k))).symm
    by_cases hk : k.val < S.numInner
    · dsimp only [secIdx]; rw [dif_pos hk, hFG_succ]; left
      refine (S.innerMain_faceOf_edges ⟨k.val, hk⟩).2.2.2.2.2.1 (L.nbrs.get k) huv |>.mpr ⟨rfl, ?_⟩
      rcases hm_ok false with h | ⟨_, h⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h; cases h
    · obtain ⟨hvo, hkl⟩ := hsec_outer k hk
      dsimp only [secIdx]; rw [dif_neg hk, hFG_0]; right
      have hlast : S.lastIdx = k := Fin.ext hkl.symm
      refine (S.outer_edges_of_mem hvo).2.2.2.2.2.2 (L.nbrs.get k) huv |>.mpr ⟨by rw [hlast], ?_⟩
      rw [hlast]; rcases hm_ok true with h | ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; cases h; exact Or.inr h
  have hsec_end_y : ∀ k : Fin S.m,
      (∀ b : Bool, S.sectorMode b k = FaceMode.keepY ∨ (b = false ∧ S.sectorMode b k = FaceMode.expandYX) ∨ (b = true ∧ S.sectorMode b k = FaceMode.expandXY)) →
      let u := L.nbrs.get ⟨(k.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩
      (y, y.succAbove u) ∈ q4 (F_G.get (ι (secIdx k))) ∨
      (y.succAbove u, y) ∈ q4 (F_G.get (ι (secIdx k))) := by
    intro k hm_ok u
    have huv : u ≠ S.v := ((q11 G hxy).ne_of_adj ((L.nbrs_mem_iff _).mp (List.get_mem _ _))).symm
    by_cases hk : k.val < S.numInner
    · dsimp only [secIdx]; rw [dif_pos hk, hFG_succ]; right
      refine (S.innerMain_faceOf_edges ⟨k.val, hk⟩).2.2.2.2.2.2 u huv |>.mpr ⟨rfl, ?_⟩
      rcases hm_ok false with h | ⟨_, h⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h; cases h
    · obtain ⟨hvo, hkl⟩ := hsec_outer k hk
      dsimp only [secIdx]; rw [dif_neg hk, hFG_0]; left
      have hlast : S.lastIdx = k := Fin.ext hkl.symm
      have h0_eq : (⟨0, hm_pos⟩ : Fin S.m) = ⟨(k.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ :=
        Fin.ext (by dsimp only; rw [hkl, show S.m - 1 + 1 = S.m by omega, Nat.mod_self])
      refine (S.outer_edges_of_mem hvo).2.2.2.2.2.1 u huv |>.mpr ⟨by dsimp only [u]; rw [h0_eq], ?_⟩
      rw [hlast]; rcases hm_ok true with h | ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; cases h; exact Or.inr h
  have ha1 := S.ha1
  have ha_lt := S.a.isLt
  have hextraA_idx : ∀ (hya : S.inYa), ∃ jA : Fin F_G.length,
      jA.val = D.inner.length + 1 ∧
      q88 G F_G (ι (secIdx (q15 hm_pos S.r S.a))) jA ∧
      q88 G F_G (ι (secIdx (q15 hm_pos S.r ⟨S.a.val - 1, by omega⟩))) jA := by
    intro hya
    have hlenA : S.extraA.length = 1 := by dsimp only [extraA]; rw [if_pos hya]; rfl
    let jA : Fin F_G.length := ⟨D.inner.length + 1, by omega⟩
    have hjA_eq : F_G.get jA = [x, y.succAbove S.wa, y] := by
      simp only [F_G, inner', jA, List.get_eq_getElem, List.getElem_cons_succ]
      rw [List.getElem_append_left (by rw [List.length_append, S.innerMain_len, hlenA]; omega),
          List.getElem_append_right (by rw [S.innerMain_len])]
      simp only [S.innerMain_len, Nat.sub_self, extraA, hya, ↓reduceIte, List.getElem_cons_zero]
    refine ⟨jA, rfl, ?_, ?_⟩
    · refine hfaceAdj_of_mem hya (hsec_start_y (q15 hm_pos S.r S.a) fun b => Or.inl (by
        dsimp only [sectorMode]; rw [q22, if_neg (lt_irrefl _), if_pos rfl, if_pos hya]))
        (Or.inr (by rw [hjA_eq, S.extraA_edges_iff]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · let am1 : Fin S.m := ⟨S.a.val - 1, by omega⟩
      have hnext : (⟨((q15 hm_pos S.r am1).val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ : Fin S.m) = q15 hm_pos S.r S.a := by
        apply Fin.ext; dsimp only [q15, am1]; rw [Nat.mod_add_mod, add_assoc, show S.a.val - 1 + 1 = S.a.val by omega]
      have hmem := hsec_end_x (q15 hm_pos S.r am1) fun b => Or.inl (by
        dsimp only [sectorMode]; rw [q22, if_pos (by dsimp only [am1]; omega)])
      rw [hnext] at hmem
      exact hfaceAdj_of_mem ((S.hX_iff S.a).mpr le_rfl) hmem
        (Or.inl (by rw [hjA_eq, S.extraA_edges_iff]; exact Or.inl ⟨rfl, rfl⟩))
  have hextra0_idx : ∀ (hy0 : S.inY0), ∃ j0 : Fin F_G.length,
      j0.val = D.inner.length + S.extraA.length + 1 ∧
      q88 G F_G (ι (secIdx (q15 hm_pos S.r ⟨0, hm_pos⟩))) j0 ∧
      q88 G F_G (ι (secIdx (q15 hm_pos S.r ⟨S.m - 1, by omega⟩))) j0 := by
    intro hy0
    have hlen0 : S.extra0.length = 1 := by dsimp only [extra0]; rw [if_pos hy0]; rfl
    let j0 : Fin F_G.length := ⟨D.inner.length + S.extraA.length + 1, by omega⟩
    have hj0_eq : F_G.get j0 = [x, y, y.succAbove S.w0] := by
      simp only [F_G, inner', j0, List.get_eq_getElem, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [List.length_append, S.innerMain_len])]
      simp only [List.length_append, S.innerMain_len, Nat.sub_self, extra0, hy0, ↓reduceIte, List.getElem_cons_zero]
    refine ⟨j0, rfl, ?_, ?_⟩
    · refine hfaceAdj_of_mem ((S.hX_iff ⟨0, hm_pos⟩).mpr (Nat.zero_le _))
        (hsec_start_x (q15 hm_pos S.r ⟨0, hm_pos⟩) fun b => Or.inl (by
          dsimp only [sectorMode]; rw [q22, if_pos (by dsimp only; omega)]))
        (Or.inr (by rw [hj0_eq, S.extra0_edges_iff]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · have hnext : (⟨((q15 hm_pos S.r ⟨S.m - 1, by omega⟩).val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ : Fin S.m) = q15 hm_pos S.r ⟨0, hm_pos⟩ := by
        apply Fin.ext; dsimp only [q15]; rw [Nat.mod_add_mod, add_assoc, show S.m - 1 + 1 = S.m by omega, Nat.add_mod_right, add_zero]
      have hmem := hsec_end_y (q15 hm_pos S.r ⟨S.m - 1, by omega⟩) fun b => Or.inl (by
        dsimp only [sectorMode]; rw [q22]
        by_cases ham : S.a.val = S.m - 1
        · rw [if_neg (by dsimp only; omega), if_pos (by dsimp only; exact ham.symm), if_pos (S.ha_last_inY ham).1]
        · rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega), if_neg (by dsimp only; omega), if_pos hy0])
      rw [hnext] at hmem
      exact hfaceAdj_of_mem hy0 hmem (Or.inl (by rw [hj0_eq, S.extra0_edges_iff]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)))
  refine q148 D.dual_conn ι ?_ ?_
  · intro a_f b_f hab
    obtain ⟨e, heA_ne, heB_ne⟩ := hab
    let u₁ := e.val.1; let u₂ := e.val.2
    have heA : (u₁, u₂) ∈ q4 (F_H.get a_f) ∨ (u₂, u₁) ∈ q4 (F_H.get a_f) := by
      by_contra h; exact heA_ne (by dsimp only [q31]; exact if_neg h)
    have heB : (u₁, u₂) ∈ q4 (F_H.get b_f) ∨ (u₂, u₁) ∈ q4 (F_H.get b_f) := by
      by_contra h; exact heB_ne (by dsimp only [q31]; exact if_neg h)
    have hu_adj : (q11 G hxy).Adj u₁ u₂ := e.2.2
    by_cases h1v : u₁ ≠ S.v ∧ u₂ ≠ S.v
    · have hlift_mem : ∀ (idx : Fin F_H.length),
          ((u₁, u₂) ∈ q4 (F_H.get idx) ∨ (u₂, u₁) ∈ q4 (F_H.get idx)) →
          ((y.succAbove u₁, y.succAbove u₂) ∈ q4 (F_G.get (ι idx)) ∨
           (y.succAbove u₂, y.succAbove u₁) ∈ q4 (F_G.get (ι idx))) := by
        intro idx hmem
        by_cases h0 : idx.val = 0
        · have hidx0 : idx = ⟨0, by simp [F_H]⟩ := Fin.ext h0
          subst hidx0; rw [hFG_0]
          have hFH0 : F_H.get ⟨0, by simp [F_H]⟩ = D.outer := rfl; rw [hFH0] at hmem
          by_cases hvo : S.v ∈ D.outer
          · have happ := (S.outer_edges_of_mem hvo).1
            exact hmem.imp (happ u₁ u₂ h1v.1 h1v.2).mpr (happ u₂ u₁ h1v.2 h1v.1).mpr
          · have hout : S.outer' = D.outer.map y.succAbove := dif_neg hvo; rw [hout]
            have hm := q51 y D.outer (by have := D.outer_cyc.1; omega)
            exact hmem.imp (hm u₁ u₂).mpr (hm u₂ u₁).mpr
        · let i : Fin D.inner.length := ⟨idx.val - 1, by have := idx.isLt; simp only [F_H, List.length_cons] at this; omega⟩
          have hidx_eq : idx = ⟨i.val + 1, by simp [F_H]⟩ := Fin.ext (by dsimp only [i]; omega)
          rw [hidx_eq, hFG_succ i]
          have hFHi : F_H.get idx = D.inner.get i := by rw [hidx_eq]; simp [F_H, List.get_eq_getElem]
          rw [hFHi] at hmem
          by_cases hvi : S.v ∈ D.inner.get i
          · obtain ⟨k, hk⟩ := L.faceOf_surj i hvi
            rw [← hk] at hmem ⊢
            have happ := (S.innerMain_faceOf_edges k).1
            exact hmem.imp (happ u₁ u₂ h1v.1 h1v.2).mpr (happ u₂ u₁ h1v.2 h1v.1).mpr
          · rw [S.innerMain_get_of_not_mem i hvi]
            have hm := q51 y (D.inner.get i) (by have := (D.inner_cyc _ (List.get_mem _ i)).1; omega)
            exact hmem.imp (hm u₁ u₂).mpr (hm u₂ u₁).mpr
      have hGadj : G.Adj (y.succAbove u₁) (y.succAbove u₂) := by
        rcases hu_adj.2 with h | ⟨h, _⟩ | ⟨h, _⟩; exact h; exact absurd h h1v.1; exact absurd h h1v.2
      exact Relation.ReflTransGen.single (hfaceAdj_of_mem hGadj (hlift_mem a_f heA) (hlift_mem b_f heB))
    · have hex_u : ∃ u : Fin n, (q11 G hxy).Adj S.v u ∧
          ((S.v, u) ∈ q4 (F_H.get a_f) ∨ (u, S.v) ∈ q4 (F_H.get a_f)) ∧
          ((S.v, u) ∈ q4 (F_H.get b_f) ∨ (u, S.v) ∈ q4 (F_H.get b_f)) := by
        by_cases h1 : u₁ = S.v
        · exact ⟨u₂, h1 ▸ hu_adj, h1 ▸ heA, h1 ▸ heB⟩
        · have h2 : u₂ = S.v := by tauto
          exact ⟨u₁, (h2 ▸ hu_adj).symm, (h2 ▸ heA).symm, (h2 ▸ heB).symm⟩
      obtain ⟨u, hadj_vu, hA_vu, hB_vu⟩ := hex_u
      obtain ⟨k₀, hk₀⟩ := List.mem_iff_get.mp ((L.nbrs_mem_iff u).mpr hadj_vu)
      let i₀ := q73 hm_pos S.r k₀
      let k_prev : Fin S.m := ⟨(k₀.val + S.m - 1) % S.m, Nat.mod_lt _ hm_pos⟩
      let i_prev : Fin S.m := ⟨(i₀.val + S.m - 1) % S.m, Nat.mod_lt _ hm_pos⟩
      have hkp_next : (⟨(k_prev.val + 1) % S.m, Nat.mod_lt _ hm_pos⟩ : Fin S.m) = k₀ := Fin.ext (q136 hm_pos k₀)
      have hrot_ip : q15 hm_pos S.r i_prev = k_prev := q168 hm_pos S.r k₀
      have hinv_kp : q73 hm_pos S.r k_prev = i_prev := by rw [← hrot_ip, q22]
      have hidx_two : ∀ idx : Fin F_H.length,
          ((S.v, u) ∈ q4 (F_H.get idx) ∨ (u, S.v) ∈ q4 (F_H.get idx)) →
          idx = secIdx k₀ ∨ idx = secIdx k_prev := by
        intro idx hmem
        by_cases h0 : idx.val = 0
        · have hidx0 : idx = ⟨0, by simp [F_H]⟩ := Fin.ext h0
          have hFH0 : F_H.get idx = D.outer := by rw [hidx0]; rfl
          rw [hFH0] at hmem; rw [hidx0]
          have hvo : S.v ∈ D.outer := by
            rcases hmem with h | h
            · obtain ⟨j, hj, _⟩ := (q7 (by have := D.outer_cyc.1; omega) S.v u).mp h; exact hj ▸ List.get_mem _ j
            · obtain ⟨j, _, hj⟩ := (q7 (by have := D.outer_cyc.1; omega) u S.v).mp h; exact hj ▸ List.get_mem _ _
          rcases hmem with hvu | huv
          · have hu0 := q30 D.outer_cyc hvu (L.outer_start hvo).1
            have hk00 := congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans hu0))
            have hkp_last : k_prev.val = S.m - 1 := by dsimp only [k_prev]; rw [hk00, zero_add, Nat.mod_eq_of_lt (by omega)]
            right; dsimp only [secIdx]; rw [dif_neg (by dsimp only [numInner]; rw [if_pos hvo]; omega)]
          · have hum := q41 D.outer_cyc huv (L.outer_start hvo).2.1
            have hk0_last := congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans hum))
            dsimp only at hk0_last
            left; dsimp only [secIdx]; rw [dif_neg (by dsimp only [numInner]; rw [if_pos hvo]; omega)]
        · let i : Fin D.inner.length := ⟨idx.val - 1, by have := idx.isLt; simp only [F_H, List.length_cons] at this; omega⟩
          have hidx_eq : idx = ⟨i.val + 1, by simp [F_H]⟩ := Fin.ext (by dsimp only [i]; omega)
          have hFHi : F_H.get idx = D.inner.get i := by rw [hidx_eq]; simp [F_H, List.get_eq_getElem]
          rw [hFHi] at hmem
          have hcyc := D.inner_cyc _ (List.get_mem _ i)
          have hvi : S.v ∈ D.inner.get i := by
            rcases hmem with h | h
            · obtain ⟨j, hj, _⟩ := (q7 (by have := hcyc.1; omega) S.v u).mp h; exact hj ▸ List.get_mem _ j
            · obtain ⟨j, _, hj⟩ := (q7 (by have := hcyc.1; omega) u S.v).mp h; exact hj ▸ List.get_mem _ _
          obtain ⟨k_in, hk_in⟩ := L.faceOf_surj i hvi
          rcases hmem with hvu | huv
          · have he1 := hk_in ▸ (L.faceOf_edges k_in).1
            have hu_eq := q30 hcyc hvu he1
            have hk_eq := congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans hu_eq)); dsimp only at hk_eq
            have hk_lt : k₀.val < S.numInner := hk_eq ▸ k_in.isLt
            left; rw [hidx_eq]; dsimp only [secIdx]; rw [dif_pos hk_lt]
            have hkin_eq : (⟨k₀.val, hk_lt⟩ : Fin S.numInner) = k_in := Fin.ext hk_eq; rw [hkin_eq, hk_in]
          · have he2 := hk_in ▸ (L.faceOf_edges k_in).2
            have hu_eq := q41 hcyc huv he2
            have hnext := congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd (hk₀.trans hu_eq)); dsimp only at hnext
            have hkin_lt : k_in.val < S.m := by have hk := k_in.isLt; split_ifs at hk <;> omega
            have hkp_eq : k_prev.val = k_in.val := by
              by_cases h1 : k_in.val = S.m - 1
              · have hk00 : k₀.val = 0 := by rw [hnext, h1, show S.m - 1 + 1 = S.m by omega, Nat.mod_self]
                dsimp only [k_prev]; rw [hk00, zero_add, Nat.mod_eq_of_lt (by omega)]; exact h1.symm
              · rw [Nat.mod_eq_of_lt (by omega)] at hnext
                dsimp only [k_prev]; rw [hnext, show k_in.val + 1 + S.m - 1 = k_in.val + S.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hkin_lt]
            have hkp_lt : k_prev.val < S.numInner := hkp_eq ▸ k_in.isLt
            right; rw [hidx_eq]; dsimp only [secIdx]; rw [dif_pos hkp_lt]
            have hkin_eq : (⟨k_prev.val, hkp_lt⟩ : Fin S.numInner) = k_in := Fin.ext hkp_eq; rw [hkin_eq, hk_in]
      have hsymm_conn : ∀ p q : Fin F_G.length,
          Relation.ReflTransGen (q88 G F_G) p q →
          Relation.ReflTransGen (q88 G F_G) q p := by
        intro p q h; induction h with
        | refl => exact .refl
        | tail _ hstep ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hfaceAdj_symm hstep)) ih
      suffices hpair : Relation.ReflTransGen (q88 G F_G) (ι (secIdx k₀)) (ι (secIdx k_prev)) by
        rcases hidx_two a_f hA_vu with rfl | rfl <;> rcases hidx_two b_f hB_vu with rfl | rfl
        · exact .refl
        · exact hpair
        · exact hsymm_conn _ _ hpair
        · exact .refl
      by_cases hA_split : i₀ = S.a ∧ S.inYa
      · obtain ⟨hi0a, hya⟩ := hA_split
        obtain ⟨jA, _, hadj1, hadj2⟩ := hextraA_idx hya
        have hk0_eq : k₀ = q15 hm_pos S.r S.a := by rw [← hi0a, q17]
        have hkp_eq : k_prev = q15 hm_pos S.r ⟨S.a.val - 1, by omega⟩ := by
          rw [← hrot_ip]; congr 1; apply Fin.ext; dsimp only [i_prev]; rw [hi0a]
          rw [show S.a.val + S.m - 1 = (S.a.val - 1) + S.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hk0_eq, hkp_eq]
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hadj1) (Relation.ReflTransGen.single (hfaceAdj_symm hadj2))
      · by_cases h0_split : i₀.val = 0 ∧ S.inY0
        · obtain ⟨hi0, hy0⟩ := h0_split
          obtain ⟨j0, _, hadj1, hadj2⟩ := hextra0_idx hy0
          have hi0_eq : i₀ = ⟨0, hm_pos⟩ := Fin.ext hi0
          have hk0_eq : k₀ = q15 hm_pos S.r ⟨0, hm_pos⟩ := by rw [← hi0_eq, q17]
          have hkp_eq : k_prev = q15 hm_pos S.r ⟨S.m - 1, by omega⟩ := by
            rw [← hrot_ip]; congr 1; apply Fin.ext; dsimp only [i_prev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hk0_eq, hkp_eq]
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hadj1) (Relation.ReflTransGen.single (hfaceAdj_symm hadj2))
        · by_cases hle : i₀.val ≤ S.a.val
          · have hGadj : G.Adj x (y.succAbove (L.nbrs.get k₀)) := by
              have := (S.hX_iff i₀).mpr hle; rwa [q17] at this
            have h1 := hsec_start_x k₀ fun b => by
              dsimp only [sectorMode]
              by_cases hlt : i₀.val < S.a.val
              · rw [if_pos hlt]; exact Or.inl rfl
              · have heq : i₀ = S.a := Fin.ext (by omega)
                have hnya : ¬ S.inYa := fun h => hA_split ⟨heq, h⟩
                rw [if_neg hlt, if_pos (congr_arg Fin.val heq), if_neg hnya]; cases b <;> simp
            have h2 := hsec_end_x k_prev fun b => by
              dsimp only [sectorMode]; rw [hinv_kp]
              by_cases hi0 : i₀.val = 0
              · have hny0 : ¬ S.inY0 := fun h => h0_split ⟨hi0, h⟩
                have ham : S.a.val < S.m - 1 := by by_contra hge; exact hny0 (S.ha_last_inY (by omega)).2
                have hip_last : i_prev.val = S.m - 1 := by dsimp only [i_prev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
                rw [hip_last, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hny0]; cases b <;> simp
              · have hip_lt : i_prev.val < S.a.val := by
                  dsimp only [i_prev]; rw [show i₀.val + S.m - 1 = (i₀.val - 1) + S.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i₀.isLt; omega)]; omega
                rw [if_pos hip_lt]; exact Or.inl rfl
            rw [hkp_next] at h2
            exact Relation.ReflTransGen.single (hfaceAdj_of_mem hGadj h1 h2)
          · have hgt : S.a.val < i₀.val := by omega
            have hGadj : G.Adj y (y.succAbove (L.nbrs.get k₀)) := by
              have := (S.hY_iff i₀).mpr (Or.inl hgt); rwa [q17] at this
            have h1 := hsec_start_y k₀ fun b => by
              cases b <;> dsimp only [sectorMode] <;> rw [if_neg (by omega), if_neg (by omega)] <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp
            have h2 := hsec_end_y k_prev fun b => by
              have hip_ge : S.a.val ≤ i_prev.val := by
                dsimp only [i_prev]; rw [show i₀.val + S.m - 1 = (i₀.val - 1) + S.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i₀.isLt; omega)]; omega
              have hip_lt : i_prev.val < S.m - 1 := by
                dsimp only [i_prev]; rw [show i₀.val + S.m - 1 = (i₀.val - 1) + S.m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i₀.isLt; omega)]; have := i₀.isLt; omega
              cases b <;> dsimp only [sectorMode] <;> rw [hinv_kp, if_neg (by omega)]
              · by_cases heq : i_prev.val = S.a.val
                · rw [if_pos heq]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
                · rw [if_neg heq, if_pos hip_lt]; exact Or.inl rfl
              · by_cases heq : i_prev.val = S.a.val
                · rw [if_pos heq]; simp only [↓reduceIte]; split_ifs <;> simp
                · rw [if_neg heq, if_pos hip_lt]; exact Or.inl rfl
            rw [hkp_next] at h2
            exact Relation.ReflTransGen.single (hfaceAdj_of_mem hGadj h1 h2)
  · intro j
    by_cases hj : j.val < F_H.length
    · exact ⟨⟨j.val, hj⟩, by have : ι ⟨j.val, hj⟩ = j := Fin.ext rfl; rw [this]⟩
    · have hFH_len : F_H.length = D.inner.length + 1 := by simp [F_H]
      have hFG_len' : (S.outer' :: S.inner').length = D.inner.length + S.extraA.length + S.extra0.length + 1 := hlen_FG
      have hjlt : j.val < (S.outer' :: S.inner').length := j.isLt
      by_cases hA : j.val = D.inner.length + 1 ∧ S.inYa
      · obtain ⟨jA, hjA_val, hadj1, _⟩ := hextraA_idx hA.2
        have hj_eq : j = jA := Fin.ext (by omega)
        exact ⟨secIdx (q15 hm_pos S.r S.a), hj_eq ▸ Relation.ReflTransGen.single (hfaceAdj_symm hadj1)⟩
      · have hAlen : S.extraA.length = if S.inYa then 1 else 0 := by dsimp only [extraA]; split_ifs <;> rfl
        have hy0 : S.inY0 := by
          by_contra hny0
          have h0len : S.extra0.length = 0 := by dsimp only [extra0]; rw [if_neg hny0]; rfl
          by_cases hya : S.inYa
          · have hjne : j.val ≠ D.inner.length + 1 := fun h => hA ⟨h, hya⟩
            rw [if_pos hya] at hAlen; omega
          · rw [if_neg hya] at hAlen; omega
        obtain ⟨j0, hj0_val, hadj1, _⟩ := hextra0_idx hy0
        have h0len : S.extra0.length = 1 := by dsimp only [extra0]; rw [if_pos hy0]; rfl
        have hj_eq : j = j0 := Fin.ext (by
          by_cases hya : S.inYa
          · have hjne : j.val ≠ D.inner.length + 1 := fun h => hA ⟨h, hya⟩
            rw [if_pos hya] at hAlen; omega
          · rw [if_neg hya] at hAlen; omega)
        exact ⟨secIdx (q15 hm_pos S.r ⟨0, hm_pos⟩), hj_eq ▸ Relation.ReflTransGen.single (hfaceAdj_symm hadj1)⟩
end q45
lemma q169 {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {h3G : q44 G}
    {x y : Fin (n + 1)} {hxy : G.Adj x y}
    {h3H : q44 (q11 G hxy)}
    {D : q10 (q11 G hxy)}
    {L : q179 D (q14 (G.ne_of_adj hxy))}
    (S : q45 h3G hxy h3H D L) :
    Nonempty (q10 G) := by
  obtain ⟨houter_cyc, hinner_cyc, ε, _, hpos_inj, houter_conv, hinner_conv⟩ := S.surg_cycles_and_convexity
  refine ⟨{
    pos := S.posε ε
    pos_inj := hpos_inj
    outer := S.outer'
    inner := S.inner'
    outer_cyc := houter_cyc
    inner_cyc := hinner_cyc
    outer_conv := houter_conv
    inner_conv := hinner_conv
    edge_outer := fun p q hpq => by
      have hadj : G.Adj p q := houter_cyc.2.2 (p, q) hpq
      have hnot : (q, p) ∉ q4 S.outer' := q49 houter_cyc hpq
      exact ⟨hnot, by rw [S.surg_count_all p q hadj, if_neg hnot], by rw [S.surg_count_all q p hadj.symm, if_pos hpq]⟩
    edge_inner := fun p q hadj _ h2 => by rw [S.surg_count_all p q hadj, if_neg h2]
    euler_len := S.surg_euler_len
    dual_conn := S.surg_dual_conn
  }⟩
lemma q133 {dir₀ w : ℂ} {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 ≤ δ) (hδ2 : δ < 2 * Real.pi)
    (heq : w / dir₀ = (c : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)) :
    q19 dir₀ w = δ := by
  dsimp only [q19]
  rw [heq, Complex.arg_real_mul _ hc]
  by_cases hle : δ ≤ Real.pi
  · have harg : (Complex.exp ((δ : ℂ) * Complex.I)).arg = δ := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hle⟩
    rw [harg, if_pos hδ0]
  · push Not at hle
    have hexp : Complex.exp ((δ : ℂ) * Complex.I) = Complex.exp (((δ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      have : ((δ : ℂ) * Complex.I) = ((δ - 2 * Real.pi : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have harg : (Complex.exp ((δ : ℂ) * Complex.I)).arg = δ - 2 * Real.pi := by
      rw [hexp, Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
    rw [harg, if_neg (by linarith)]; ring
lemma q67 {n : ℕ} {G : SimpleGraph (Fin n)} {D : q10 G}
    {v : Fin n} (L : q179 D v) (s : Fin L.nbrs.length) :
    let hm_pos : 0 < L.nbrs.length := by have := L.nbrs_len; omega
    let dir_s : ℂ := toC (D.pos (L.nbrs.get s)) - toC (D.pos v)
    StrictMono (fun t : Fin L.nbrs.length =>
      q19 dir_s (toC (D.pos (L.nbrs.get (q15 hm_pos s.val t))) - toC (D.pos v))) := by
  intro hm_pos dir_s
  let z : Fin L.nbrs.length → ℂ := fun k => toC (D.pos (L.nbrs.get k)) - toC (D.pos v)
  let α : Fin L.nbrs.length → ℝ := fun k => q19 L.dir₀ (z k)
  have hz_ne : ∀ k, z k ≠ 0 := fun k h => by
    have hsub := sub_eq_zero.mp h
    have hpos : D.pos (L.nbrs.get k) = D.pos v := Prod.ext (congr_arg Complex.re hsub) (congr_arg Complex.im hsub)
    exact G.ne_of_adj ((L.nbrs_mem_iff _).mp (List.get_mem _ k)) (D.pos_inj hpos).symm
  have hshift : ∀ k : Fin L.nbrs.length,
      q19 dir_s (z k) = if α s ≤ α k then α k - α s else α k - α s + 2 * Real.pi := by
    intro k
    obtain ⟨rs, hrs, hzs⟩ := q64 L.dir₀_ne (hz_ne s)
    obtain ⟨rk, hrk, hzk⟩ := q64 L.dir₀_ne (hz_ne k)
    have hαs := q16 L.dir₀ (z s)
    have hαk := q16 L.dir₀ (z k)
    let δ : ℝ := if α s ≤ α k then α k - α s else α k - α s + 2 * Real.pi
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; split_ifs <;> linarith
    have hδ2 : δ < 2 * Real.pi := by dsimp only [δ]; split_ifs <;> linarith
    have hdiv : z k / dir_s = ((rk / rs : ℝ) : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) := by
      have hrs_ne : (rs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrs)
      have hexp_s : Complex.exp ((α s : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hexp_eq : Complex.exp ((α k : ℂ) * Complex.I) / Complex.exp ((α s : ℂ) * Complex.I) =
          Complex.exp ((δ : ℂ) * Complex.I) := by
        rw [← Complex.exp_sub]
        dsimp only [δ]; split_ifs
        · congr 1; push_cast; ring
        · have : ((α k - α s + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
              ((α k : ℂ) * Complex.I - (α s : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by push_cast; ring
          rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hds : dir_s = (rs : ℂ) * L.dir₀ * Complex.exp ((α s : ℂ) * Complex.I) := hzs
      rw [hzk, hds, Complex.ofReal_div]
      rw [← hexp_eq]
      dsimp only [α]
      field_simp [hrs_ne, L.dir₀_ne, hexp_s]
    exact q133 (div_pos hrk hrs) hδ0 hδ2 hdiv
  intro t₁ t₂ hlt
  dsimp only
  rw [hshift (q15 hm_pos s.val t₁), hshift (q15 hm_pos s.val t₂)]
  let m := L.nbrs.length
  let k₁ := q15 hm_pos s.val t₁
  let k₂ := q15 hm_pos s.val t₂
  have ht1 := t₁.isLt; have ht2 := t₂.isLt; have hs := s.isLt
  have htlt : t₁.val < t₂.val := hlt
  have hα1 := q16 L.dir₀ (z k₁)
  have hα2 := q16 L.dir₀ (z k₂)
  by_cases h1 : s.val + t₁.val < m <;> by_cases h2 : s.val + t₂.val < m
  · have hk1 : k₁.val = s.val + t₁.val := Nat.mod_eq_of_lt h1
    have hk2 : k₂.val = s.val + t₂.val := Nat.mod_eq_of_lt h2
    have hsk1 : α s ≤ α k₁ := L.ang_strictMono.monotone (show s ≤ k₁ by rw [Fin.le_def]; omega)
    have hsk2 : α s ≤ α k₂ := L.ang_strictMono.monotone (show s ≤ k₂ by rw [Fin.le_def]; omega)
    have hk12 : α k₁ < α k₂ := L.ang_strictMono (show k₁ < k₂ by rw [Fin.lt_def]; omega)
    rw [if_pos hsk1, if_pos hsk2]; linarith
  · have hk1 : k₁.val = s.val + t₁.val := Nat.mod_eq_of_lt h1
    have hk2 : k₂.val = s.val + t₂.val - m := by
      dsimp only [k₂, q15]
      have : s.val + t₂.val = (s.val + t₂.val - m) + m := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsk1 : α s ≤ α k₁ := L.ang_strictMono.monotone (show s ≤ k₁ by rw [Fin.le_def]; omega)
    have hk2s : α k₂ < α s := L.ang_strictMono (show k₂ < s by rw [Fin.lt_def]; omega)
    rw [if_pos hsk1, if_neg (not_le_of_gt hk2s)]; linarith
  · omega
  · have hk1 : k₁.val = s.val + t₁.val - m := by
      dsimp only [k₁, q15]
      have : s.val + t₁.val = (s.val + t₁.val - m) + m := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hk2 : k₂.val = s.val + t₂.val - m := by
      dsimp only [k₂, q15]
      have : s.val + t₂.val = (s.val + t₂.val - m) + m := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hk1s : α k₁ < α s := L.ang_strictMono (show k₁ < s by rw [Fin.lt_def]; omega)
    have hk2s : α k₂ < α s := L.ang_strictMono (show k₂ < s by rw [Fin.lt_def]; omega)
    have hk12 : α k₁ < α k₂ := L.ang_strictMono (show k₁ < k₂ by rw [Fin.lt_def]; omega)
    rw [if_neg (not_le_of_gt hk1s), if_neg (not_le_of_gt hk2s)]; linarith
lemma q112 {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (h3G : q44 G)
    (hNoObs : ∀ (x y : Fin (n + 1)) (C : List (Fin (n + 1))), G.Adj x y → q60 G C → x ∉ C → y ∉ C →
      (∀ a b c : Fin C.length, a ≠ b → b ≠ c → a ≠ c → G.Adj x (C.get a) → G.Adj x (C.get b) → G.Adj x (C.get c) →
        G.Adj y (C.get a) → G.Adj y (C.get b) → ¬ G.Adj y (C.get c)) ∧
      (∀ a b c d : Fin C.length, q183 a b c d → G.Adj x (C.get a) → G.Adj x (C.get c) → G.Adj y (C.get b) → ¬ G.Adj y (C.get d)))
    {x y : Fin (n + 1)} (hxy : G.Adj x y)
    (h3H : q44 (q11 G hxy))
    (D : q10 (q11 G hxy)) :
    Nonempty (q10 G) := by
  let H := q11 G hxy
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  let v : Fin n := q14 hxy_ne
  have hxv : y.succAbove v = x := q5 hxy_ne
  let L := q114 h3H D v
  let m := L.nbrs.length
  have hm3 : 3 ≤ m := L.nbrs_len
  have hm_pos : 0 < m := by omega
  let inX : Fin m → Prop := fun k => G.Adj x (y.succAbove (L.nbrs.get k))
  let inY : Fin m → Prop := fun k => G.Adj y (y.succAbove (L.nbrs.get k))
  have hcov : ∀ k : Fin m, inX k ∨ inY k := by
    intro k
    have hadjH : H.Adj v (L.nbrs.get k) := (L.nbrs_mem_iff _).mp (List.get_mem _ k)
    rcases hadjH.2 with hG | ⟨_, hG⟩ | ⟨hkv, _⟩
    · exact Or.inl (by dsimp only [inX]; rwa [hxv] at hG)
    · exact Or.inr hG
    · exact absurd hkv hadjH.1.symm
  have hX2 : 2 ≤ (Finset.univ.filter inX).card := by
    have hdeg := q35 h3G x
    have hy_mem : y ∈ Finset.univ.filter (fun w => G.Adj x w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    have herase : 2 ≤ ((Finset.univ.filter (fun w => G.Adj x w)).erase y).card := by
      rw [Finset.card_erase_of_mem hy_mem]; omega
    refine le_trans herase ?_
    refine Finset.card_le_card_of_injOn (fun z =>
      if hz : z ≠ y ∧ G.Adj x z then
        Classical.choose (List.mem_iff_get.mp ((L.nbrs_mem_iff (q14 hz.1)).mpr
          ⟨fun hv_eq => (G.ne_of_adj hz.2) (by rw [← hxv, hv_eq, q5]),
           Or.inl (by rw [hxv, q5]; exact hz.2)⟩))
      else ⟨0, hm_pos⟩) ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [inX]; rw [dif_pos hz]
      have hspec := Classical.choose_spec (List.mem_iff_get.mp ((L.nbrs_mem_iff (q14 hz.1)).mpr
        ⟨fun hv_eq => (G.ne_of_adj hz.2) (by rw [← hxv, hv_eq, q5]),
         Or.inl (by rw [hxv, q5]; exact hz.2)⟩))
      rw [hspec, q5]; exact hz.2
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      simp only [dif_pos hz₁, dif_pos hz₂] at heq
      have h1 := Classical.choose_spec (List.mem_iff_get.mp ((L.nbrs_mem_iff (q14 hz₁.1)).mpr
        ⟨fun hv_eq => (G.ne_of_adj hz₁.2) (by rw [← hxv, hv_eq, q5]),
         Or.inl (by rw [hxv, q5]; exact hz₁.2)⟩))
      have h2 := Classical.choose_spec (List.mem_iff_get.mp ((L.nbrs_mem_iff (q14 hz₂.1)).mpr
        ⟨fun hv_eq => (G.ne_of_adj hz₂.2) (by rw [← hxv, hv_eq, q5]),
         Or.inl (by rw [hxv, q5]; exact hz₂.2)⟩))
      rw [heq] at h1
      have hp : q14 hz₁.1 = q14 hz₂.1 := h1.symm.trans h2
      rw [← q5 hz₁.1, ← q5 hz₂.1, hp]
  have hY2 : 2 ≤ (Finset.univ.filter inY).card := by
    have hdeg := q35 h3G y
    have hx_mem : x ∈ Finset.univ.filter (fun w => G.Adj y w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
    have herase : 2 ≤ ((Finset.univ.filter (fun w => G.Adj y w)).erase x).card := by
      rw [Finset.card_erase_of_mem hx_mem]; omega
    refine le_trans herase ?_
    refine Finset.card_le_card_of_injOn (fun z =>
      if hz : z ≠ x ∧ G.Adj y z then
        Classical.choose (List.mem_iff_get.mp ((L.nbrs_mem_iff (q14 (G.ne_of_adj hz.2).symm)).mpr
          ⟨fun hv_eq => hz.1 (by rw [← q5 (G.ne_of_adj hz.2).symm, ← hv_eq, hxv]),
           Or.inr (Or.inl ⟨rfl, by rw [q5]; exact hz.2⟩)⟩))
      else ⟨0, hm_pos⟩) ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [inY]; rw [dif_pos hz]
      have hspec := Classical.choose_spec (List.mem_iff_get.mp ((L.nbrs_mem_iff (q14 (G.ne_of_adj hz.2).symm)).mpr
        ⟨fun hv_eq => hz.1 (by rw [← q5 (G.ne_of_adj hz.2).symm, ← hv_eq, hxv]),
         Or.inr (Or.inl ⟨rfl, by rw [q5]; exact hz.2⟩)⟩))
      rw [hspec, q5]; exact hz.2
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      simp only [dif_pos hz₁, dif_pos hz₂] at heq
      have h1 := Classical.choose_spec (List.mem_iff_get.mp ((L.nbrs_mem_iff (q14 (G.ne_of_adj hz₁.2).symm)).mpr
        ⟨fun hv_eq => hz₁.1 (by rw [← q5 (G.ne_of_adj hz₁.2).symm, ← hv_eq, hxv]),
         Or.inr (Or.inl ⟨rfl, by rw [q5]; exact hz₁.2⟩)⟩))
      have h2 := Classical.choose_spec (List.mem_iff_get.mp ((L.nbrs_mem_iff (q14 (G.ne_of_adj hz₂.2).symm)).mpr
        ⟨fun hv_eq => hz₂.1 (by rw [← q5 (G.ne_of_adj hz₂.2).symm, ← hv_eq, hxv]),
         Or.inr (Or.inl ⟨rfl, by rw [q5]; exact hz₂.2⟩)⟩))
      rw [heq] at h1
      have hp : q14 (G.ne_of_adj hz₁.2).symm = q14 (G.ne_of_adj hz₂.2).symm := h1.symm.trans h2
      rw [← q5 (G.ne_of_adj hz₁.2).symm, ← q5 (G.ne_of_adj hz₂.2).symm, hp]
  let C : List (Fin (n + 1)) := L.linkCycle.map y.succAbove
  have hC_cyc : q60 G C := by
    have hm2 : 2 ≤ L.linkCycle.length := by have := L.linkCycle_cyc.1; omega
    refine ⟨by rw [List.length_map]; exact L.linkCycle_cyc.1, L.linkCycle_cyc.2.1.map y.succAbove_right_injective, fun e he => ?_⟩
    obtain ⟨idx, h1, h2⟩ := (q7 (by rw [List.length_map]; exact hm2) e.1 e.2).mp he
    let idx' : Fin L.linkCycle.length := ⟨idx.val, by rw [← List.length_map (f := y.succAbove)]; exact idx.isLt⟩
    let u₁ := L.linkCycle.get idx'
    let u₂ := L.linkCycle.get ⟨(idx'.val + 1) % L.linkCycle.length, Nat.mod_lt _ (by omega)⟩
    have he1 : e.1 = y.succAbove u₁ := by rw [← h1, List.get_eq_getElem, List.getElem_map]; rfl
    have he2 : e.2 = y.succAbove u₂ := by rw [← h2, List.get_eq_getElem, List.getElem_map]; simp [C, idx', u₂, List.get_eq_getElem, List.length_map]
    have hu1v : u₁ ≠ v := fun h => by
      have hm : u₁ ∈ L.linkCycle := List.get_mem _ idx'
      rw [h] at hm; exact L.v_not_mem_linkCycle hm
    have hu2v : u₂ ≠ v := fun h => by
      have hm : u₂ ∈ L.linkCycle := List.get_mem _ _
      rw [h] at hm; exact L.v_not_mem_linkCycle hm
    have he_mem : (u₁, u₂) ∈ q4 L.linkCycle := (q7 hm2 u₁ u₂).mpr ⟨idx', rfl, rfl⟩
    rw [he1, he2]
    rcases (L.linkCycle_cyc.2.2 (u₁, u₂) he_mem).2 with hG | ⟨h1v, _⟩ | ⟨h2v, _⟩
    · exact hG
    · exact absurd h1v hu1v
    · exact absurd h2v hu2v
  have hxC : x ∉ C := fun h => by
    obtain ⟨u, hu, hux⟩ := List.mem_map.mp h
    exact L.v_not_mem_linkCycle ((y.succAbove_right_injective (hux.trans hxv.symm)) ▸ hu)
  have hyC : y ∉ C := fun h => by obtain ⟨u, _, huy⟩ := List.mem_map.mp h; exact Fin.succAbove_ne y u huy
  let idxC : Fin m → Fin C.length := fun k => ⟨(L.nbrIdx k).val, by simp [C]⟩
  have hidxC_mono : StrictMono idxC := fun k₁ k₂ h => L.nbrIdx_strictMono h
  have hidxC_get : ∀ k : Fin m, C.get (idxC k) = y.succAbove (L.nbrs.get k) := fun k => by
    simp only [C, idxC, List.get_eq_getElem, List.getElem_map]; exact congrArg y.succAbove (L.nbrIdx_get k)
  rcases q116 hm3 inX inY hcov hX2 hY2 with
    ⟨a, b, c, hab, hbc, hac, hxa, hya, hxb, hyb, hxc, hyc⟩ |
    ⟨a, b, c, d, hord, hxa, hyb, hxc, hyd⟩ |
    ⟨r, a, ha1, hX_iff, hY_iff⟩
  · exact False.elim ((hNoObs x y C hxy hC_cyc hxC hyC).1 _ _ _
      (fun h => hab (hidxC_mono.injective h)) (fun h => hbc (hidxC_mono.injective h))
      (fun h => hac (hidxC_mono.injective h))
      (hidxC_get a ▸ hxa) (hidxC_get b ▸ hxb) (hidxC_get c ▸ hxc)
      (hidxC_get a ▸ hya) (hidxC_get b ▸ hyb) (hidxC_get c ▸ hyc))
  · exact False.elim ((hNoObs x y C hxy hC_cyc hxC hyC).2 _ _ _ _
      (q161 hidxC_mono hord)
      (hidxC_get a ▸ hxa) (hidxC_get c ▸ hxc) (hidxC_get b ▸ hyb) (hidxC_get d ▸ hyd))
  ·
    let k_of : Fin m → Fin m := fun i => q15 hm_pos r i
    let w : Fin m → Fin n := fun i => L.nbrs.get (k_of i)
    let inYa : Prop := G.Adj y (y.succAbove (w a))
    let inY0 : Prop := G.Adj y (y.succAbove (w ⟨0, hm_pos⟩))
    let k₁ : Fin m := k_of a
    let k₂ : Fin m := k_of ⟨m - 1, by omega⟩
    let isOut (k_m : Fin m) : Prop := v ∈ D.outer ∧ k_m.val = m - 1
    have hvec_ne : ∀ k : Fin m, toC (D.pos (L.nbrs.get k)) - toC (D.pos v) ≠ 0 := fun k h => by
      have hsub := sub_eq_zero.mp h
      have hpos : D.pos (L.nbrs.get k) = D.pos v := Prod.ext (congr_arg Complex.re hsub) (congr_arg Complex.im hsub)
      exact H.ne_of_adj ((L.nbrs_mem_iff _).mp (List.get_mem _ k)) (D.pos_inj hpos).symm
    have hinner_orient : ∀ k : Fin m, ¬ isOut k →
        0 < q6 (D.pos v) (D.pos (L.nbrs.get k)) (D.pos (L.nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩)) := by
      intro k hno
      have hk_in : k.val < (if v ∈ D.outer then m - 1 else m) := by
        split_ifs with hvo
        · have hne : k.val ≠ m - 1 := fun h => hno ⟨hvo, h⟩; have := k.isLt; omega
        · exact k.isLt
      let k' : Fin (if v ∈ D.outer then m - 1 else m) := ⟨k.val, hk_in⟩
      let i := L.faceOf k'
      have hF_cyc := D.inner_cyc _ (List.get_mem _ i)
      have hF_conv := D.inner_conv _ (List.get_mem _ i)
      have he1 : (v, L.nbrs.get k) ∈ q4 (D.inner.get i) := (L.faceOf_edges k').1
      have he2 : (L.nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩, v) ∈ q4 (D.inner.get i) := (L.faceOf_edges k').2
      have hnext_mem : L.nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ ∈ D.inner.get i := by
        obtain ⟨idx, h1, _⟩ := (q7 (by have := hF_cyc.1; omega) _ v).mp he2
        exact h1 ▸ List.get_mem _ idx
      have hne_v : L.nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ ≠ v :=
        (H.ne_of_adj ((L.nbrs_mem_iff _).mp (List.get_mem _ _))).symm
      have hne_k : L.nbrs.get ⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩ ≠ L.nbrs.get k := fun h => by
        have hidx := congr_arg Fin.val (List.nodup_iff_injective_get.mp L.nbrs_nd h)
        dsimp only at hidx; have hklt := k.isLt
        by_cases hl : k.val = m - 1
        · rw [hl, show m - 1 + 1 = m by omega, Nat.mod_self] at hidx; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hidx; omega
      exact hF_conv.2 (v, L.nbrs.get k) he1 _ hnext_mem hne_v hne_k
    have hdir_signs : ∀ (dir_ref : ℂ) (hdir : dir_ref ≠ 0) (φ : ℝ),
        let dC : ℂ := dir_ref * Complex.exp ((φ : ℂ) * Complex.I)
        let d : Point := (dC.re, dC.im)
        d ≠ (0, 0) ∧
        (∀ k : Fin m,
          (0 < Real.sin (q19 dir_ref (toC (D.pos (L.nbrs.get k)) - toC (D.pos v)) - φ) →
            0 < q6 (D.pos v) ((D.pos v).1 + d.1, (D.pos v).2 + d.2) (D.pos (L.nbrs.get k))) ∧
          (Real.sin (q19 dir_ref (toC (D.pos (L.nbrs.get k)) - toC (D.pos v)) - φ) < 0 →
            0 < q6 (D.pos v) (D.pos (L.nbrs.get k)) ((D.pos v).1 + d.1, (D.pos v).2 + d.2))) := by
      intro dir_ref hdir φ dC d
      have hdC_ne : dC ≠ 0 := mul_ne_zero hdir (Complex.exp_ne_zero _)
      have hd_ne : d ≠ (0, 0) := fun h => hdC_ne (Complex.ext (congr_arg Prod.fst h) (congr_arg Prod.snd h))
      refine ⟨hd_ne, fun k => ?_⟩
      obtain ⟨rk, hrk, hzk⟩ := q64 hdir (hvec_ne k)
      have hor := q160 (D.pos v) (D.pos (L.nbrs.get k)) dir_ref rk
        (q19 dir_ref (toC (D.pos (L.nbrs.get k)) - toC (D.pos v))) φ hzk
      have hpos_coeff : 0 < rk * ‖dir_ref‖ ^ 2 := mul_pos hrk (sq_pos_of_pos (norm_pos_iff.mpr hdir))
      constructor
      · intro hsin; dsimp only [d, dC] at hor ⊢; rw [hor]; exact mul_pos hpos_coeff hsin
      · intro hsin; dsimp only [d, dC] at hor ⊢
        rw [q36, q57, q36, q36, hor]
        nlinarith
    have ha_last_inY : a.val = m - 1 → inYa ∧ inY0 := by
      intro ha_eq
      have hsub : Finset.univ.filter inY ⊆ (if inYa then {k₁} else ∅) ∪ (if inY0 then {k_of ⟨0, hm_pos⟩} else ∅) := by
        intro k hk
        have h1 := (hY_iff (q73 hm_pos r k)).mp (by rw [q17]; exact (Finset.mem_filter.mp hk).2)
        have hlt_a : ¬ a.val < (q73 hm_pos r k).val := by have := (q73 hm_pos r k).isLt; omega
        rcases h1 with hbad | ⟨heq, hya⟩ | ⟨heq0, hy0⟩
        · exact absurd hbad hlt_a
        · rw [Finset.mem_union, if_pos hya]; left; dsimp only [k₁, k_of]; rw [Finset.mem_singleton, ← heq, q17]
        · rw [Finset.mem_union, if_pos hy0]; right; rw [Finset.mem_singleton]
          have : q73 hm_pos r k = ⟨0, hm_pos⟩ := Fin.ext heq0; dsimp only [k_of]; rw [← this, q17]
      have hcard := Finset.card_le_card hsub
      have hle : ((if inYa then ({k₁} : Finset (Fin m)) else ∅) ∪ (if inY0 then {k_of ⟨0, hm_pos⟩} else ∅)).card ≤
          (if inYa then 1 else 0) + (if inY0 then 1 else 0) :=
        le_trans (Finset.card_union_le _ _) (by split_ifs <;> simp)
      have hcomb : 2 ≤ (if inYa then 1 else 0) + (if inY0 then 1 else 0) := le_trans (le_trans hY2 hcard) hle
      by_cases h1 : inYa <;> by_cases h2 : inY0 <;> simp [h1, h2] at hcomb; exact ⟨h1, h2⟩
    have ha_penult_inY : a.val = m - 2 → inYa ∨ inY0 := by
      intro ha_eq; by_contra hboth; push Not at hboth
      have hsub : Finset.univ.filter inY ⊆ {k₂} := by
        intro k hk
        have h1 := (hY_iff (q73 hm_pos r k)).mp (by rw [q17]; exact (Finset.mem_filter.mp hk).2)
        rcases h1 with hgt | ⟨_, hya⟩ | ⟨_, hy0⟩
        · have hlast : (q73 hm_pos r k).val = m - 1 := by have := (q73 hm_pos r k).isLt; omega
          rw [Finset.mem_singleton]
          have : q73 hm_pos r k = ⟨m - 1, by omega⟩ := Fin.ext hlast
          dsimp only [k₂, k_of]; rw [← this, q17]
        · exact absurd hya hboth.1
        · exact absurd hy0 hboth.2
      have hcard := Finset.card_le_card hsub; simp at hcard; omega
    have hfinish : ∀ (dir_ref : ℂ) (hdir : dir_ref ≠ 0) (φ : ℝ),
        let θ : Fin m → ℝ := fun i => q19 dir_ref (toC (D.pos (w i)) - toC (D.pos v))
        (inYa → Real.sin (θ a - φ) < 0) →
        (inY0 → 0 < Real.sin (θ ⟨0, hm_pos⟩ - φ)) →
        (¬ inYa → ¬ isOut k₁ → Real.sin (θ a - φ) < 0 ∧ Real.sin (θ ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩ - φ) < 0) →
        (¬ inYa → isOut k₁ → 0 < Real.sin (θ a - φ) ∧ 0 < Real.sin (θ ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩ - φ)) →
        (a.val < m - 1 → ¬ inY0 → ¬ isOut k₂ → 0 < Real.sin (θ ⟨m - 1, by omega⟩ - φ) ∧ 0 < Real.sin (θ ⟨0, hm_pos⟩ - φ)) →
        (a.val < m - 1 → ¬ inY0 → isOut k₂ → Real.sin (θ ⟨m - 1, by omega⟩ - φ) < 0 ∧ Real.sin (θ ⟨0, hm_pos⟩ - φ) < 0) →
        Nonempty (q10 G) := by
      intro dir_ref hdir φ θ h1 h2 h3 h4 h5 h6
      let dC : ℂ := dir_ref * Complex.exp ((φ : ℂ) * Complex.I)
      let d : Point := (dC.re, dC.im)
      obtain ⟨hd_ne, hds⟩ := hdir_signs dir_ref hdir φ
      exact q169 (h3G := h3G) (h3H := h3H) {
        r := r, a := a, ha1 := ha1, hX_iff := hX_iff, hY_iff := hY_iff, hY2 := hY2
        d := d, hd_ne := hd_ne
        hsign_wa := fun hya => (hds (k_of a)).2 (h1 hya)
        hsign_w0 := fun hy0 => (hds (k_of ⟨0, hm_pos⟩)).1 (h2 hy0)
        hsign_k1_in := fun hnya hno => ⟨(hds (k_of a)).2 (h3 hnya hno).1, (hds (k_of ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩)).2 (h3 hnya hno).2⟩
        hsign_k1_out := fun hnya hvo hkl => ⟨(hds (k_of a)).1 (h4 hnya ⟨hvo, hkl⟩).1, (hds (k_of ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩)).1 (h4 hnya ⟨hvo, hkl⟩).2⟩
        hsign_k2_in := fun ham hny0 hno => ⟨(hds (k_of ⟨m - 1, by omega⟩)).1 (h5 ham hny0 hno).1, (hds (k_of ⟨0, hm_pos⟩)).1 (h5 ham hny0 hno).2⟩
        hsign_k2_out := fun ham hny0 hvo hkl => ⟨(hds (k_of ⟨m - 1, by omega⟩)).2 (h6 ham hny0 ⟨hvo, hkl⟩).1, (hds (k_of ⟨0, hm_pos⟩)).2 (h6 ham hny0 ⟨hvo, hkl⟩).2⟩
      }
    have hk_rot_shift : ∀ (s : Fin m) (j : Fin m),
        q15 hm_pos s.val j = k_of ⟨((q73 hm_pos r s).val + j.val) % m, Nat.mod_lt _ hm_pos⟩ := by
      intro s j; apply Fin.ext; dsimp only [q15, k_of]
      have hs : (r + (q73 hm_pos r s).val) % m = s.val := congr_arg Fin.val (q17 hm_pos r s)
      rw [Nat.add_mod_mod, ← add_assoc, ← Nat.mod_add_mod (r + (q73 hm_pos r s).val), hs]
    by_cases ham_eq : a.val = m - 1
    ·
      obtain ⟨hya, hy0⟩ := ha_last_inY ham_eq
      have ha_eq : a = ⟨m - 1, by omega⟩ := Fin.ext ham_eq
      by_cases hout1 : isOut k₁
      ·
        have hk1_last : k₁ = ⟨m - 1, by omega⟩ := Fin.ext hout1.2
        have hk0_zero : k_of ⟨0, hm_pos⟩ = ⟨0, hm_pos⟩ := by
          apply Fin.ext; dsimp only [k_of, q15]
          have h1 : (r + (m - 1)) % m = m - 1 := by simpa [k₁, k_of, q15, ham_eq] using hout1.2
          have h2 : ((r + (m - 1)) % m + 1) % m = 0 := by rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
          rw [Nat.mod_add_mod, add_assoc, show m - 1 + 1 = m by omega, Nat.add_mod_right] at h2
          simpa using h2
        let β : ℝ := q19 L.dir₀ (toC (D.pos (w a)) - toC (D.pos v))
        have hβ0 : 0 < β := by
          have h0 := q46 L.dir₀_ne
          have hlt := L.ang_strictMono (show (⟨0, hm_pos⟩ : Fin m) < ⟨m - 1, by omega⟩ from by rw [Fin.lt_def]; dsimp only; omega)
          dsimp only at hlt
          have hka : k_of a = ⟨m - 1, by omega⟩ := hk1_last
          dsimp only [β, w]; rw [hka]; rw [← L.dir₀_eq] at hlt; linarith
        have hβpi : β < Real.pi := by
          have hka : k_of a = ⟨m - 1, by omega⟩ := hk1_last
          dsimp only [β, w]; rw [hka]; exact (L.outer_start hout1.1).2.2 _
        have hθ0 : q19 L.dir₀ (toC (D.pos (w ⟨0, hm_pos⟩)) - toC (D.pos v)) = 0 := by
          dsimp only [w]; rw [hk0_zero, ← L.dir₀_eq]; exact q46 L.dir₀_ne
        refine hfinish L.dir₀ L.dir₀_ne (Real.pi + β / 2) ?_ ?_ (fun h => absurd hya h) (fun h => absurd hya h) (fun h => by omega) (fun h => by omega)
        · intro _; dsimp only; change Real.sin (β - (Real.pi + β / 2)) < 0
          have : Real.sin (β - (Real.pi + β / 2)) = -Real.sin (Real.pi - β / 2) := by rw [← Real.sin_neg]; congr 1; ring
          rw [this]; linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith : Real.pi - β / 2 < Real.pi)]
        · intro _; dsimp only; rw [hθ0, ← Real.sin_add_two_pi]
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      ·
        let dir_a : ℂ := toC (D.pos (w a)) - toC (D.pos v)
        have hdir_a : dir_a ≠ 0 := hvec_ne k₁
        have hk0_next : k_of ⟨0, hm_pos⟩ = ⟨(k₁.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
          apply Fin.ext; dsimp only [k₁, k_of, q15]
          rw [Nat.mod_add_mod, add_assoc, ham_eq, show m - 1 + 1 = m by omega, Nat.add_mod_right, add_zero]
        have hor : 0 < q6 (D.pos v) (D.pos (w a)) (D.pos (w ⟨0, hm_pos⟩)) := by
          dsimp only [w]; rw [hk0_next]; exact hinner_orient k₁ hout1
        let β : ℝ := q19 dir_a (toC (D.pos (w ⟨0, hm_pos⟩)) - toC (D.pos v))
        have hβ := q50 hor
        have hθa : q19 dir_a (toC (D.pos (w a)) - toC (D.pos v)) = 0 := q46 hdir_a
        refine hfinish dir_a hdir_a (β / 2) ?_ ?_ (fun h => absurd hya h) (fun h => absurd hya h) (fun h => by omega) (fun h => by omega)
        · intro _; dsimp only; rw [hθa, zero_sub, Real.sin_neg]
          linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < β / 2) (by linarith : β / 2 < Real.pi)]
        · intro _; dsimp only; change 0 < Real.sin (β - β / 2)
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    ·
      have ham : a.val < m - 1 := by have := a.isLt; omega
      have hk1_ne_k2 : k₁ ≠ k₂ := fun h => by
        have h1 := congr_arg (q73 hm_pos r) h; rw [q22, q22] at h1
        have h2 := congr_arg Fin.val h1; dsimp only at h2; omega
      by_cases hout2 : isOut k₂
      ·
        have hno1 : ¬ isOut k₁ := fun h => hk1_ne_k2 (Fin.ext (h.2.trans hout2.2.symm))
        have hk_id : ∀ i : Fin m, k_of i = i := by
          intro i; apply Fin.ext; dsimp only [k_of, q15]
          have h1 : (r + (m - 1)) % m = m - 1 := hout2.2
          have hr0 : r % m = 0 := by
            have h2 : ((r + (m - 1)) % m + 1) % m = 0 := by rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
            rw [Nat.mod_add_mod, add_assoc, show m - 1 + 1 = m by omega, Nat.add_mod_right] at h2; exact h2
          rw [← Nat.mod_add_mod, hr0, zero_add, Nat.mod_eq_of_lt i.isLt]
        let θ : Fin m → ℝ := fun i => q19 L.dir₀ (toC (D.pos (w i)) - toC (D.pos v))
        have hθ_eq : ∀ i : Fin m, θ i = q19 L.dir₀ (toC (D.pos (L.nbrs.get i)) - toC (D.pos v)) := fun i => by
          dsimp only [θ, w]; rw [hk_id]
        have hθ_mono : StrictMono θ := fun i j h => by rw [hθ_eq, hθ_eq]; exact L.ang_strictMono h
        have hθ0 : θ ⟨0, hm_pos⟩ = 0 := by rw [hθ_eq, ← L.dir₀_eq]; exact q46 L.dir₀_ne
        have hθ_lt_pi : ∀ i : Fin m, θ i < Real.pi := fun i => by rw [hθ_eq]; exact (L.outer_start hout2.1).2.2 i
        have hθ_le_last : ∀ i : Fin m, θ i ≤ θ ⟨m - 1, by omega⟩ := fun i =>
          hθ_mono.monotone (show i ≤ ⟨m - 1, by omega⟩ from by rw [Fin.le_def]; dsimp only; have := i.isLt; omega)
        have hθ_nonneg : ∀ i : Fin m, 0 ≤ θ i := fun i => (q16 L.dir₀ _).1
        by_cases hy0 : inY0
        ·
          have hθa_pos : 0 < θ a := by rw [← hθ0]; exact hθ_mono (by rw [Fin.lt_def]; dsimp only; omega)
          have hθa_pi : θ a < Real.pi := hθ_lt_pi a
          have hneg_ge : ∀ i : Fin m, a.val ≤ i.val → Real.sin (θ i - (Real.pi + θ a / 2)) < 0 := by
            intro i hi
            have hle : θ a ≤ θ i := hθ_mono.monotone hi
            have hlt : θ i < Real.pi := hθ_lt_pi i
            have : Real.sin (θ i - (Real.pi + θ a / 2)) = -Real.sin (Real.pi + θ a / 2 - θ i) := by
              rw [← Real.sin_neg]; congr 1; ring
            rw [this]; linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < Real.pi + θ a / 2 - θ i) (by linarith : Real.pi + θ a / 2 - θ i < Real.pi)]
          refine hfinish L.dir₀ L.dir₀_ne (Real.pi + θ a / 2)
            (fun _ => hneg_ge a le_rfl)
            (fun _ => by dsimp only; change 0 < Real.sin (θ ⟨0, hm_pos⟩ - (Real.pi + θ a / 2)); rw [hθ0, ← Real.sin_add_two_pi]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
            (fun _ _ => ⟨hneg_ge a le_rfl, hneg_ge ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩)
            (fun _ h => absurd h hno1)
            (fun _ h => absurd hy0 h) (fun _ h => absurd hy0 h)
        ·
          let φ := (θ ⟨m - 1, by omega⟩ + Real.pi) / 2
          have hθlast_pi : θ ⟨m - 1, by omega⟩ < Real.pi := hθ_lt_pi ⟨m - 1, by omega⟩
          have hall_neg : ∀ i : Fin m, Real.sin (θ i - φ) < 0 := by
            intro i
            have h0 := hθ_nonneg i; have hle := hθ_le_last i
            have : Real.sin (θ i - φ) = -Real.sin (φ - θ i) := by rw [← Real.sin_neg]; congr 1; ring
            rw [this]; linarith [Real.sin_pos_of_pos_of_lt_pi (by dsimp only [φ]; linarith : 0 < φ - θ i) (by dsimp only [φ]; linarith : φ - θ i < Real.pi)]
          refine hfinish L.dir₀ L.dir₀_ne φ
            (fun _ => hall_neg a) (fun h => absurd h hy0)
            (fun _ _ => ⟨hall_neg a, hall_neg _⟩) (fun _ h => absurd h hno1)
            (fun _ _ h => absurd hout2 h) (fun _ _ _ => ⟨hall_neg _, hall_neg _⟩)
      · by_cases hout1 : isOut k₁
        ·
          let θ : Fin m → ℝ := fun i => q19 L.dir₀ (toC (D.pos (w i)) - toC (D.pos v))
          have hθ_lt_pi : ∀ i : Fin m, θ i < Real.pi := fun i => (L.outer_start hout1.1).2.2 (k_of i)
          have hθ_nonneg : ∀ i : Fin m, 0 ≤ θ i := fun i => (q16 L.dir₀ _).1
          have hθ_le_last : ∀ i : Fin m, θ i ≤ θ a := fun i => by
            dsimp only [θ, w]
            exact L.ang_strictMono.monotone (show k_of i ≤ k₁ from by rw [Fin.le_def, hout1.2]; have := (k_of i).isLt; omega)
          by_cases hya : inYa
          ·
            have hk_m1_le_0 : (k_of ⟨m - 1, by omega⟩).val < (k_of ⟨0, hm_pos⟩).val := by
              have hne : k₂.val ≠ m - 1 := fun h => hout2 ⟨hout1.1, h⟩
              have hnext : (k₂.val + 1) % m = (k_of ⟨0, hm_pos⟩).val := by
                dsimp only [k₂, k_of, q15]
                rw [Nat.mod_add_mod, add_assoc, show m - 1 + 1 = m by omega, Nat.add_mod_right, add_zero]
              have hk2lt := k₂.isLt
              rw [Nat.mod_eq_of_lt (by omega)] at hnext; omega
            have hk_0_lt_a : (k_of ⟨0, hm_pos⟩).val < k₁.val := by
              have hne : (k_of ⟨0, hm_pos⟩).val ≠ m - 1 := fun h => by
                have h1 : k_of ⟨0, hm_pos⟩ = k₁ := Fin.ext (h.trans hout1.2.symm)
                have h2 := congr_arg (q73 hm_pos r) h1; rw [q22, q22] at h2
                have h3 := congr_arg Fin.val h2; dsimp only at h3; omega
              have := (k_of ⟨0, hm_pos⟩).isLt; omega
            have h12 : θ ⟨m - 1, by omega⟩ ≤ θ ⟨0, hm_pos⟩ :=
              le_of_lt (L.ang_strictMono (show k_of ⟨m - 1, by omega⟩ < k_of ⟨0, hm_pos⟩ by rw [Fin.lt_def]; exact hk_m1_le_0))
            have h23 : θ ⟨0, hm_pos⟩ < θ a :=
              L.ang_strictMono (show k_of ⟨0, hm_pos⟩ < k₁ by rw [Fin.lt_def]; exact hk_0_lt_a)
            obtain ⟨φ, hs1, hs2, hs3, _⟩ := q95 (hθ_nonneg ⟨m - 1, by omega⟩) h12 h23 le_rfl
              (by linarith [hθ_lt_pi a, Real.pi_pos]) (by linarith [hθ_lt_pi ⟨0, hm_pos⟩, hθ_nonneg ⟨m - 1, by omega⟩])
              (by linarith [Real.pi_pos])
            refine hfinish L.dir₀ L.dir₀_ne φ
              (fun _ => hs3) (fun _ => hs2)
              (fun h => absurd hya h) (fun h => absurd hya h)
              (fun _ _ _ => ⟨hs1, hs2⟩) (fun _ _ h => absurd h hout2)
          ·
            let φ := (θ a - Real.pi) / 2
            have hθa_pi : θ a < Real.pi := hθ_lt_pi a
            have hall_pos : ∀ i : Fin m, 0 < Real.sin (θ i - φ) := fun i =>
              Real.sin_pos_of_pos_of_lt_pi (by dsimp only [φ]; linarith [hθ_nonneg i]) (by dsimp only [φ]; linarith [hθ_le_last i])
            refine hfinish L.dir₀ L.dir₀_ne φ
              (fun h => absurd h hya) (fun _ => hall_pos _)
              (fun _ h => absurd hout1 h) (fun _ _ => ⟨hall_pos a, hall_pos _⟩)
              (fun _ _ _ => ⟨hall_pos _, hall_pos _⟩) (fun _ _ h => absurd h hout2)
        ·
          by_cases ha_pen : a.val = m - 2
          ·
            rcases ha_penult_inY ha_pen with hya | hy0
            ·
              let dir2 : ℂ := toC (D.pos (w ⟨m - 1, by omega⟩)) - toC (D.pos v)
              have hdir2 : dir2 ≠ 0 := hvec_ne k₂
              let θ : Fin m → ℝ := fun i => q19 dir2 (toC (D.pos (w i)) - toC (D.pos v))
              have hmono := q67 L k₂
              have hrot_0 : q15 hm_pos k₂.val ⟨0, hm_pos⟩ = k₂ := by
                apply Fin.ext; dsimp only [q15]; rw [add_zero, Nat.mod_eq_of_lt k₂.isLt]
              have hrot_1 : q15 hm_pos k₂.val ⟨1, by omega⟩ = k_of ⟨0, hm_pos⟩ := by
                rw [hk_rot_shift k₂ ⟨1, by omega⟩]; congr 1; apply Fin.ext
                dsimp only [k₂, k_of]; rw [q22]; dsimp only
                rw [show m - 1 + 1 = m by omega, Nat.mod_self]
              have hrot_a : q15 hm_pos k₂.val ⟨a.val + 1, by omega⟩ = k₁ := by
                rw [hk_rot_shift k₂ ⟨a.val + 1, by omega⟩]; congr 1; apply Fin.ext
                dsimp only [k₂, k_of]; rw [q22]; dsimp only
                rw [show m - 1 + (a.val + 1) = a.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
              have hθ_m1 : θ ⟨m - 1, by omega⟩ = 0 := q46 hdir2
              have hθ_0_lt_a : θ ⟨0, hm_pos⟩ < θ a := by
                have hlt := hmono (show (⟨1, by omega⟩ : Fin m) < ⟨a.val + 1, by omega⟩ from by rw [Fin.lt_def]; dsimp only; omega)
                dsimp only at hlt; rw [hrot_1, hrot_a] at hlt; exact hlt
              have hθ_0_pos : 0 < θ ⟨0, hm_pos⟩ := by
                have hlt := hmono (show (⟨0, hm_pos⟩ : Fin m) < ⟨1, by omega⟩ from by rw [Fin.lt_def]; dsimp only; omega)
                dsimp only at hlt; rw [hrot_0, hrot_1] at hlt; exact hθ_m1 ▸ hlt
              have hk0_next : k_of ⟨0, hm_pos⟩ = ⟨(k₂.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
                rw [← hrot_1]; rfl
              have hθ_0_pi : θ ⟨0, hm_pos⟩ < Real.pi := by
                have hor : 0 < q6 (D.pos v) (D.pos (w ⟨m - 1, by omega⟩)) (D.pos (w ⟨0, hm_pos⟩)) := by
                  dsimp only [w]; rw [hk0_next]; exact hinner_orient k₂ hout2
                exact (q50 hor).2
              obtain ⟨φ, hs1, hs2, hs3, _⟩ := q95 (le_of_eq hθ_m1.symm)
                (by linarith) hθ_0_lt_a le_rfl (q16 dir2 _).2 (by linarith) (by linarith [Real.pi_pos])
              refine hfinish dir2 hdir2 φ
                (fun _ => hs3) (fun _ => hs2)
                (fun h => absurd hya h) (fun h => absurd hya h)
                (fun _ _ _ => ⟨hs1, hs2⟩) (fun _ _ h => absurd h hout2)
            ·
              let k₀ := k_of ⟨0, hm_pos⟩
              let dir0 : ℂ := toC (D.pos (w ⟨0, hm_pos⟩)) - toC (D.pos v)
              have hdir0 : dir0 ≠ 0 := hvec_ne k₀
              let θ : Fin m → ℝ := fun i => q19 dir0 (toC (D.pos (w i)) - toC (D.pos v))
              have hmono := q67 L k₀
              have hrot_i : ∀ i : Fin m, q15 hm_pos k₀.val i = k_of i := fun i => by
                rw [hk_rot_shift k₀ i]; congr 1; apply Fin.ext
                dsimp only [k₀, k_of]; rw [q22]; dsimp only; rw [zero_add, Nat.mod_eq_of_lt i.isLt]
              have hθ_0 : θ ⟨0, hm_pos⟩ = 0 := q46 hdir0
              have hθ_0_lt_a : θ ⟨0, hm_pos⟩ < θ a := by
                have hlt := hmono (show (⟨0, hm_pos⟩ : Fin m) < a from by rw [Fin.lt_def]; dsimp only; omega)
                dsimp only at hlt; rw [hrot_i, hrot_i] at hlt; exact hlt
              have hθ_a_lt_m1 : θ a < θ ⟨m - 1, by omega⟩ := by
                have hlt := hmono (show a < ⟨m - 1, by omega⟩ from by rw [Fin.lt_def]; dsimp only; omega)
                dsimp only at hlt; rw [hrot_i, hrot_i] at hlt; exact hlt
              have ha1_eq : (⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
                Fin.ext (by dsimp only; rw [ha_pen, show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)])
              have hk2_next : k₂ = ⟨(k₁.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
                apply Fin.ext; dsimp only [k₁, k₂, k_of, q15]
                rw [Nat.mod_add_mod, add_assoc, ha_pen, show m - 2 + 1 = m - 1 by omega]
              have hwidth_a : θ ⟨m - 1, by omega⟩ - θ a < Real.pi := by
                have hor : 0 < q6 (D.pos v) (D.pos (w a)) (D.pos (w ⟨m - 1, by omega⟩)) := by
                  have hkm : k_of ⟨m - 1, by omega⟩ = ⟨(k₁.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := hk2_next
                  dsimp only [w]; rw [hkm]; exact hinner_orient k₁ hout1
                have hiff := (q33 hdir0 (hvec_ne k₁) (hvec_ne k₂)).mp hor
                rcases hiff with ⟨_, hlt⟩ | ⟨hgt, _⟩
                · exact hlt
                · linarith
              obtain ⟨φ, _, hs2, hs3, hs4⟩ := q95 (le_of_eq hθ_0.symm) le_rfl
                hθ_0_lt_a (le_of_lt hθ_a_lt_m1) (q16 dir0 _).2 (by linarith [Real.pi_pos]) hwidth_a
              refine hfinish dir0 hdir0 φ
                (fun _ => hs3) (fun _ => hs2)
                (fun _ _ => ⟨hs3, by rw [ha1_eq]; exact hs4⟩) (fun _ h => absurd h hout1)
                (fun _ h => absurd hy0 h) (fun _ h => absurd hy0 h)
          ·
            have ha_lt : a.val < m - 2 := by omega
            let dir2 : ℂ := toC (D.pos (w ⟨m - 1, by omega⟩)) - toC (D.pos v)
            have hdir2 : dir2 ≠ 0 := hvec_ne k₂
            let θ : Fin m → ℝ := fun i => q19 dir2 (toC (D.pos (w i)) - toC (D.pos v))
            have hmono := q67 L k₂
            have hrot_0 : q15 hm_pos k₂.val ⟨0, hm_pos⟩ = k₂ := by
              apply Fin.ext; dsimp only [q15]; rw [add_zero, Nat.mod_eq_of_lt k₂.isLt]
            have hrot_1 : q15 hm_pos k₂.val ⟨1, by omega⟩ = k_of ⟨0, hm_pos⟩ := by
              rw [hk_rot_shift k₂ ⟨1, by omega⟩]; congr 1; apply Fin.ext
              dsimp only [k₂, k_of]; rw [q22]; dsimp only; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            have hrot_a : q15 hm_pos k₂.val ⟨a.val + 1, by omega⟩ = k₁ := by
              rw [hk_rot_shift k₂ ⟨a.val + 1, by omega⟩]; congr 1; apply Fin.ext
              dsimp only [k₂, k_of]; rw [q22]; dsimp only
              rw [show m - 1 + (a.val + 1) = a.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
            have hrot_a1 : q15 hm_pos k₂.val ⟨a.val + 2, by omega⟩ = k_of ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
              rw [hk_rot_shift k₂ ⟨a.val + 2, by omega⟩]; congr 1; apply Fin.ext
              dsimp only [k₂, k_of]; rw [q22]; dsimp only
              rw [show m - 1 + (a.val + 2) = (a.val + 1) + m by omega, Nat.add_mod_right]
            have hθ_m1 : θ ⟨m - 1, by omega⟩ = 0 := q46 hdir2
            have hθ_0_pos : 0 < θ ⟨0, hm_pos⟩ := by
              have hlt := hmono (show (⟨0, hm_pos⟩ : Fin m) < ⟨1, by omega⟩ from by rw [Fin.lt_def]; dsimp only; omega)
              dsimp only at hlt; rw [hrot_0, hrot_1] at hlt; exact hθ_m1 ▸ hlt
            have hθ_0_lt_a : θ ⟨0, hm_pos⟩ < θ a := by
              have hlt := hmono (show (⟨1, by omega⟩ : Fin m) < ⟨a.val + 1, by omega⟩ from by rw [Fin.lt_def]; dsimp only; omega)
              dsimp only at hlt; rw [hrot_1, hrot_a] at hlt; exact hlt
            have hθ_a_lt_a1 : θ a < θ ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
              have hlt := hmono (show (⟨a.val + 1, by omega⟩ : Fin m) < ⟨a.val + 2, by omega⟩ from by rw [Fin.lt_def]; dsimp only; omega)
              dsimp only at hlt; rw [hrot_a, hrot_a1] at hlt; exact hlt
            have hk0_next : k_of ⟨0, hm_pos⟩ = ⟨(k₂.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by rw [← hrot_1]; rfl
            have hθ_0_pi : θ ⟨0, hm_pos⟩ < Real.pi := by
              have hor : 0 < q6 (D.pos v) (D.pos (w ⟨m - 1, by omega⟩)) (D.pos (w ⟨0, hm_pos⟩)) := by
                dsimp only [w]; rw [hk0_next]; exact hinner_orient k₂ hout2
              exact (q50 hor).2
            have hk1_next : k_of ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩ = ⟨(k₁.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
              apply Fin.ext; dsimp only [k₁, k_of, q15]
              rw [Nat.mod_add_mod, add_assoc, Nat.add_mod_mod]
            have hwidth_a : θ ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩ - θ a < Real.pi := by
              have hor : 0 < q6 (D.pos v) (D.pos (w a)) (D.pos (w ⟨(a.val + 1) % m, Nat.mod_lt _ hm_pos⟩)) := by
                dsimp only [w]; rw [hk1_next]; exact hinner_orient k₁ hout1
              have hiff := (q33 hdir2 (hvec_ne k₁) (hvec_ne _)).mp hor
              rcases hiff with ⟨_, hlt⟩ | ⟨hgt, _⟩; exact hlt; linarith
            obtain ⟨φ, hs1, hs2, hs3, hs4⟩ := q95 (le_of_eq hθ_m1.symm)
              (le_of_lt (hθ_m1.symm ▸ hθ_0_pos)) hθ_0_lt_a (le_of_lt hθ_a_lt_a1)
              (q16 dir2 _).2 (by linarith) hwidth_a
            refine hfinish dir2 hdir2 φ
              (fun _ => hs3) (fun _ => hs2)
              (fun _ _ => ⟨hs3, hs4⟩) (fun _ h => absurd h hout1)
              (fun _ _ _ => ⟨hs1, hs2⟩) (fun _ _ h => absurd h hout2)
theorem q115
    (P : ∀ {m : ℕ}, SimpleGraph (Fin m) → Prop)
    (hP_con : ∀ {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {x y : Fin (m + 1)} (hxy : G.Adj x y),
      P G → P (q11 G hxy))
    (hP_obs : ∀ {m : ℕ} {G : SimpleGraph (Fin m)} (x y : Fin m) (C : List (Fin m)),
      P G → G.Adj x y → q60 G C → x ∉ C → y ∉ C →
      (∀ a b c : Fin C.length, a ≠ b → b ≠ c → a ≠ c → G.Adj x (C.get a) → G.Adj x (C.get b) → G.Adj x (C.get c) →
        G.Adj y (C.get a) → G.Adj y (C.get b) → ¬ G.Adj y (C.get c)) ∧
      (∀ a b c d : Fin C.length, q183 a b c d → G.Adj x (C.get a) → G.Adj x (C.get c) → G.Adj y (C.get b) → ¬ G.Adj y (C.get d))) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), q44 G → P G → Nonempty (q10 G) := by
  intro n
  induction n with
  | zero => intro G h3 _; exfalso; have := h3.1; omega
  | succ m ih =>
    intro G h3G hPG
    by_cases hm3 : m = 3
    · subst hm3; exact q100 h3G
    · have h5 : 5 ≤ m + 1 := by have := h3G.1; omega
      obtain ⟨x, y, hxy, h3H⟩ := q99 h5 h3G
      obtain ⟨D⟩ := ih (q11 G hxy) h3H (hP_con hxy hPG)
      exact q112 h3G (fun x y C hxy hC hx hy => hP_obs x y C hPG hxy hC hx hy) hxy h3H D
def stdTriClosed : Set Point :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 - |p.1|}
def stdTriOpen : Set Point :=
  {p | 0 < p.2 ∧ p.2 < 1 - |p.1|}
def stdTriUp : Set Point :=
  {p | 0 < p.2 ∧ p.2 ≤ 1 - |p.1|}
lemma q75 : stdTriUp ⊆ stdTriClosed := fun _ ⟨h1, h2⟩ => ⟨h1.le, h2⟩
def triFlip (p : Point) : Point := (-p.1, p.2)
lemma q170 : Continuous triFlip := by unfold triFlip; fun_prop
lemma q188 (p : Point) : triFlip (triFlip p) = p := by ext <;> simp [triFlip]
lemma q192 : Function.Injective triFlip := Function.LeftInverse.injective q188
lemma q174 {p : Point} (hp : p ∈ stdTriOpen) : triFlip p ∈ stdTriOpen := by
  simpa [triFlip, stdTriOpen] using hp
noncomputable def triGauge (u : Point) : ℝ :=
  max (-3 * u.2) (max ((3 / 2) * (u.1 + u.2)) ((3 / 2) * (-u.1 + u.2)))
lemma q165 : Continuous triGauge := by unfold triGauge; fun_prop
lemma q162 {u : Point} (hu : u ≠ (0, 0)) : 0 < triGauge u := by
  by_contra hle; push Not at hle
  have h1 : -3 * u.2 ≤ 0 := le_trans (le_max_left _ _) hle
  have h2 : (3 / 2) * (u.1 + u.2) ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
  have h3 : (3 / 2) * (-u.1 + u.2) ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
  exact hu (Prod.ext (by linarith) (by linarith))
lemma q189 {c : ℝ} (hc : 0 ≤ c) (u : Point) :
    triGauge (c * u.1, c * u.2) = c * triGauge u := by
  unfold triGauge
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
  congr 1
  · ring
  · congr 1 <;> ring
lemma q128 (p : Point) :
    p ∈ stdTriClosed ↔ triGauge (p.1, p.2 - 1 / 3) ≤ 1 := by
  simp only [stdTriClosed, Set.mem_ofPred_eq, triGauge, max_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have ha := (abs_le.mp (show |p.1| ≤ 1 - p.2 by linarith))
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by have : |p.1| ≤ 1 - p.2 := abs_le.mpr ⟨by linarith, by linarith⟩; linarith⟩
lemma q135 (p : Point) :
    p ∈ stdTriOpen ↔ triGauge (p.1, p.2 - 1 / 3) < 1 := by
  simp only [stdTriOpen, Set.mem_ofPred_eq, triGauge, max_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have ha := (abs_lt.mp (show |p.1| < 1 - p.2 by linarith))
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by have : |p.1| < 1 - p.2 := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith⟩
noncomputable def q143 (p : Point) : Point :=
  let u : Point := (p.1, p.2 - 1 / 3)
  let g := triGauge u
  (u.1 / g ^ 2, 1 / 3 + u.2 / g ^ 2)
lemma q180 {p : Point} (hp : p ≠ (0, 1 / 3)) :
    triGauge ((q143 p).1, (q143 p).2 - 1 / 3) = 1 / triGauge (p.1, p.2 - 1 / 3) := by
  have hu : (p.1, p.2 - 1 / 3) ≠ (0, 0) := fun h => hp (by
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2
    exact Prod.ext h1 (by linarith))
  set g := triGauge (p.1, p.2 - 1 / 3)
  have hg : 0 < g := q162 hu
  have h1 : ((q143 p).1, (q143 p).2 - 1 / 3) =
      ((1 / g ^ 2) * (p.1, p.2 - 1 / 3).1, (1 / g ^ 2) * (p.1, p.2 - 1 / 3).2) := by
    ext <;> simp only [q143, g] <;> ring
  rw [h1, q189 (by positivity) (p.1, p.2 - 1 / 3)]
  change 1 / g ^ 2 * g = 1 / g
  field_simp [hg.ne']
lemma q181 {p : Point} (hp : p ≠ (0, 1 / 3)) : q143 (q143 p) = p := by
  have hu : (p.1, p.2 - 1 / 3) ≠ (0, 0) := fun h => hp (by
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2
    exact Prod.ext h1 (by linarith))
  set g := triGauge (p.1, p.2 - 1 / 3)
  have hg : 0 < g := q162 hu
  have hg2 : triGauge ((q143 p).1, (q143 p).2 - 1 / 3) = 1 / g := q180 hp
  simp only [q143]
  change (p.1 / g ^ 2 / triGauge ((q143 p).1, (q143 p).2 - 1 / 3) ^ 2,
    1 / 3 + ((1 / 3 + (p.2 - 1 / 3) / g ^ 2) - 1 / 3) / triGauge ((q143 p).1, (q143 p).2 - 1 / 3) ^ 2) = p
  rw [hg2]
  ext
  · dsimp only; field_simp [hg.ne']
  · dsimp only; field_simp [hg.ne']; ring
lemma q191 : InjOn q143 {p : Point | p ≠ (0, 1 / 3)} := fun p hp q hq h => by
  have := congr_arg q143 h
  rwa [q181 hp, q181 hq] at this
lemma q138 : ContinuousOn q143 {p : Point | p ≠ (0, 1 / 3)} := by
  intro p hp
  have hu : (p.1, p.2 - 1 / 3) ≠ (0, 0) := fun h => hp (by
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2
    exact Prod.ext h1 (by linarith))
  have hg_ne : triGauge (p.1, p.2 - 1 / 3) ^ 2 ≠ 0 := (sq_pos_of_pos (q162 hu)).ne'
  have hgu : Continuous (fun q : Point => triGauge (q.1, q.2 - 1 / 3)) :=
    q165.comp (by fun_prop)
  have hc1 : ContinuousAt (fun q : Point => q.1 / triGauge (q.1, q.2 - 1 / 3) ^ 2) p :=
    (continuous_fst.continuousAt).div ((hgu.pow 2).continuousAt) hg_ne
  have hc2 : ContinuousAt (fun q : Point => 1 / 3 + (q.2 - 1 / 3) / triGauge (q.1, q.2 - 1 / 3) ^ 2) p :=
    continuousAt_const.add (((continuous_snd.sub continuous_const).continuousAt).div ((hgu.pow 2).continuousAt) hg_ne)
  exact (hc1.prodMk hc2).continuousWithinAt
lemma q151 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    q143 (2 * t - 1, 0) = (2 * t - 1, 0) := by
  have hg : triGauge (2 * t - 1, (0 : ℝ) - 1 / 3) = 1 := by
    unfold triGauge
    have h1 : -3 * ((0 : ℝ) - 1 / 3) = 1 := by ring
    have h2 : (3 / 2) * (2 * t - 1 + ((0 : ℝ) - 1 / 3)) ≤ 1 := by linarith [ht.2]
    have h3 : (3 / 2) * (-(2 * t - 1) + ((0 : ℝ) - 1 / 3)) ≤ 1 := by linarith [ht.1]
    rw [h1, max_eq_left (max_le h2 h3)]
  simp only [q143, hg]
  ext <;> norm_num
lemma q71 {p : Point} (hp : p ∉ stdTriClosed) :
    q143 p ∈ stdTriOpen := by
  have hg1 : 1 < triGauge (p.1, p.2 - 1 / 3) := by
    by_contra hle; push Not at hle; exact hp ((q128 p).mpr hle)
  have hne : p ≠ (0, 1 / 3) := fun h => by
    rw [h] at hg1; simp [triGauge] at hg1; linarith
  rw [q135, q180 hne]
  exact (div_lt_one (by linarith)).mpr hg1
def q152 {n : ℕ} (G : SimpleGraph (Fin n)) (e₀ : Edge G) : Prop :=
  ∃ (v : Fin n → Point) (p : Edge G → ℝ → Point) (frame : (e : Edge G) → e ≠ e₀ → Point → Point),
    Function.Injective v ∧
    v e₀.val.1 = (-1, 0) ∧ v e₀.val.2 = (1, 0) ∧
    (∀ w : Fin n, w ≠ e₀.val.1 → w ≠ e₀.val.2 → v w ∈ stdTriOpen) ∧
    p e₀ = (fun t => (2 * t - 1, 0)) ∧
    (∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧ Disjoint (p e '' Ioo 0 1) (range v)) ∧
    (∀ e, e ≠ e₀ → p e '' Ioo 0 1 ⊆ stdTriOpen) ∧
    (∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)) ∧
    (∀ (e : Edge G) (hne : e ≠ e₀),
      ContinuousOn (frame e hne) stdTriClosed ∧
      InjOn (frame e hne) stdTriClosed ∧
      (∀ t ∈ Icc (0 : ℝ) 1, frame e hne (2 * t - 1, 0) = p e t) ∧
      frame e hne '' stdTriUp ⊆ stdTriOpen ∧
      Disjoint (frame e hne '' stdTriUp) (range v) ∧
      (∀ f : Edge G, Disjoint (frame e hne '' stdTriUp) (p f '' Ioo 0 1))) ∧
    (∀ (e : Edge G) (hne : e ≠ e₀) (f : Edge G) (hnf : f ≠ e₀), e ≠ f →
      Disjoint (frame e hne '' stdTriUp) (frame f hnf '' stdTriUp))
noncomputable def q83 (A B C : Point) (p : Point) : Point :=
  (((1 - p.1 - p.2) / 2) * A.1 + ((1 + p.1 - p.2) / 2) * B.1 + p.2 * C.1,
   ((1 - p.1 - p.2) / 2) * A.2 + ((1 + p.1 - p.2) / 2) * B.2 + p.2 * C.2)
lemma q175 (A B C : Point) : Continuous (q83 A B C) := by unfold q83; fun_prop
lemma q139 (A B C : Point) (t : ℝ) : q83 A B C (2 * t - 1, 0) = segPt A B t := by
  ext <;> simp only [q83, segPt] <;> ring
lemma q108 (A B C p : Point) :
    q6 A B (q83 A B C p) = p.2 * q6 A B C := by
  simp only [q6, q83]; ring
lemma q109 (A B C p : Point) :
    q6 B C (q83 A B C p) = ((1 - p.1 - p.2) / 2) * q6 A B C := by
  simp only [q6, q83]; ring
lemma q156 (A B C p : Point) :
    q6 C A (q83 A B C p) = ((1 + p.1 - p.2) / 2) * q6 A B C := by
  simp only [q6, q83]; ring
lemma q193 {A B C : Point} (h : q6 A B C ≠ 0) : Function.Injective (q83 A B C) := by
  intro p q heq
  have h1 := congr_arg (q6 A B) heq
  have h2 := congr_arg (q6 B C) heq
  rw [q108, q108] at h1
  rw [q109, q109] at h2
  have hy : p.2 = q.2 := mul_right_cancel₀ h h1
  have hx' : (1 - p.1 - p.2) / 2 = (1 - q.1 - q.2) / 2 := mul_right_cancel₀ h h2
  exact Prod.ext (by linarith) hy
noncomputable def q68 (A B C : Point) (q : Point) : Point :=
  ((q6 C A q - q6 B C q) / q6 A B C, q6 A B q / q6 A B C)
lemma q134 (A B C : Point) : Continuous (q68 A B C) := by
  unfold q68 q6; fun_prop
lemma q149 {A B C : Point} (h : q6 A B C ≠ 0) (p : Point) :
    q68 A B C (q83 A B C p) = p := by
  unfold q68
  rw [q156, q109, q108]
  ext
  · dsimp only; field_simp [h]; ring
  · dsimp only; field_simp [h]
lemma q140 {A B C : Point} (h : q6 A B C ≠ 0) (q : Point) :
    q83 A B C (q68 A B C q) = q := by
  have hsum : q6 B C q + q6 C A q + q6 A B q = q6 A B C := by simp only [q6]; ring
  ext
  · simp only [q83, q68]
    field_simp [h]
    simp only [q6]; ring
  · simp only [q83, q68]
    field_simp [h]
    simp only [q6]; ring
lemma q190 {A B C : Point} (h : q6 A B C ≠ 0) : Function.Injective (q68 A B C) :=
  Function.RightInverse.injective (q140 h)
lemma q110 {A B C : Point} (h : 0 < q6 A B C) (q : Point) :
    q68 A B C q ∈ stdTriClosed ↔ 0 ≤ q6 A B q ∧ 0 ≤ q6 B C q ∧ 0 ≤ q6 C A q := by
  have hsum : q6 B C q + q6 C A q + q6 A B q = q6 A B C := by simp only [q6]; ring
  simp only [stdTriClosed, Set.mem_ofPred_eq, q68]
  have hdiv1 : 0 ≤ q6 A B q / q6 A B C ↔ 0 ≤ q6 A B q := div_nonneg_iff.trans (by
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact h1; linarith
    · intro h1; exact Or.inl ⟨h1, h.le⟩)
  rw [hdiv1]
  have hdiv2 : q6 A B q / q6 A B C ≤ 1 - |(q6 C A q - q6 B C q) / q6 A B C| ↔
      0 ≤ q6 B C q ∧ 0 ≤ q6 C A q := by
    rw [abs_div, abs_of_pos h]
    constructor
    · intro hle
      have hmul : q6 A B q + |q6 C A q - q6 B C q| ≤ q6 A B C := by
        have := (div_le_iff₀ h).mp (show (q6 A B q + |q6 C A q - q6 B C q|) / q6 A B C ≤ 1 by
          rw [add_div]; linarith)
        linarith
      have habs := abs_le.mp (show |q6 C A q - q6 B C q| ≤ q6 B C q + q6 C A q by linarith)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have habs : |q6 C A q - q6 B C q| ≤ q6 B C q + q6 C A q :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hnum : q6 A B q + |q6 C A q - q6 B C q| ≤ q6 A B C := by linarith
      have hdiv : (q6 A B q + |q6 C A q - q6 B C q|) / q6 A B C ≤ 1 :=
        (div_le_one h).mpr hnum
      rw [add_div] at hdiv; linarith
  rw [hdiv2]
def q141 (A B C : Point) : Set Point :=
  {q | 0 < q6 A B q ∧ 0 < q6 B C q ∧ 0 < q6 C A q}
noncomputable def q53 {n : ℕ} (pos : Fin n → Point) (C : List (Fin n)) : Point :=
  (((C.map fun w => (pos w).1).sum) / (C.length : ℝ),
   ((C.map fun w => (pos w).2).sum) / (C.length : ℝ))
lemma q34 {n : ℕ} {G : SimpleGraph (Fin n)} {pos : Fin n → Point}
    {C : List (Fin n)} (hC : q60 G C) (hconv : q9 pos C) :
    q53 pos C ∈ q29 pos C := by
  have hm3 := hC.1
  have hm_pos : (0 : ℝ) < (C.length : ℝ) := by exact_mod_cast (by omega : 0 < C.length)
  intro e he
  have hlin : ∀ (l : List (Fin n)),
      q6 (pos e.1) (pos e.2) (((l.map fun w => (pos w).1).sum) / (C.length : ℝ),
        ((l.map fun w => (pos w).2).sum) / (C.length : ℝ)) =
      ((l.map fun w => q6 (pos e.1) (pos e.2) (pos w)).sum +
        ((C.length : ℝ) - (l.length : ℝ)) * q6 (pos e.1) (pos e.2) (0, 0)) / (C.length : ℝ) := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, sub_zero, zero_div, zero_add]
      field_simp [hm_pos.ne']
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hstep : q6 (pos e.1) (pos e.2) (((pos a).1 + (t.map fun w => (pos w).1).sum) / (C.length : ℝ),
          ((pos a).2 + (t.map fun w => (pos w).2).sum) / (C.length : ℝ)) =
        q6 (pos e.1) (pos e.2) (((t.map fun w => (pos w).1).sum) / (C.length : ℝ),
          ((t.map fun w => (pos w).2).sum) / (C.length : ℝ)) +
        (q6 (pos e.1) (pos e.2) (pos a) - q6 (pos e.1) (pos e.2) (0, 0)) / (C.length : ℝ) := by
        simp only [q6]; field_simp [hm_pos.ne']; ring
      rw [hstep, ih]; field_simp [hm_pos.ne']; ring
  change 0 < q6 (pos e.1) (pos e.2) (q53 pos C)
  rw [q53, hlin C, sub_self, zero_mul, add_zero]
  refine div_pos ?_ hm_pos
  have hge0 : ∀ w ∈ C, 0 ≤ q6 (pos e.1) (pos e.2) (pos w) := by
    intro w hw
    by_cases h1 : w = e.1; · rw [h1, q12]
    · by_cases h2 : w = e.2; · rw [h2, q13]
      · exact (hconv.2 e he w hw h1 h2).le
  have hex : ∃ w ∈ C, 0 < q6 (pos e.1) (pos e.2) (pos w) := by
    have hcard : 3 ≤ C.toFinset.card := by rw [List.toFinset_card_of_nodup hC.2.1]; exact hm3
    have hne : (C.toFinset \ {e.1, e.2}).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h1 : ({e.1, e.2} ∩ C.toFinset).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
      rw [Finset.card_sdiff]; omega
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hconv.2 e he w hw.1 hw.2.1 hw.2.2⟩
  obtain ⟨w₀, hw₀_mem, hw₀_pos⟩ := hex
  have hsum_pos : ∀ (l : List (Fin n)), (∀ w ∈ l, 0 ≤ q6 (pos e.1) (pos e.2) (pos w)) →
      w₀ ∈ l → 0 < (l.map fun w => q6 (pos e.1) (pos e.2) (pos w)).sum := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a t ih =>
      intro hnn hmem
      simp only [List.map_cons, List.sum_cons]
      have hsum_nn : 0 ≤ (t.map fun w => q6 (pos e.1) (pos e.2) (pos w)).sum :=
        List.sum_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          exact hnn u (List.mem_cons_of_mem _ hu)
      rcases List.mem_cons.mp hmem with rfl | ht
      · linarith
      · linarith [hnn a List.mem_cons_self, ih (fun u hu => hnn u (List.mem_cons_of_mem _ hu)) ht]
  exact hsum_pos C hge0 hw₀_mem
lemma q43 {n : ℕ} {G : SimpleGraph (Fin n)} {pos : Fin n → Point}
    {C : List (Fin n)} (hC : q60 G C) (hconv : q9 pos C)
    {c : Point} (hc : c ∈ q29 pos C)
    {e₁ e₂ : Fin n × Fin n} (he1 : e₁ ∈ q4 C) (he2 : e₂ ∈ q4 C) (hne : e₁ ≠ e₂) :
    Disjoint (q141 (pos e₁.1) (pos e₁.2) c) (q141 (pos e₂.1) (pos e₂.2) c) := by
  rw [Set.disjoint_left]
  intro q ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩
  have hc1 : 0 < q6 (pos e₁.1) (pos e₁.2) c := hc e₁ he1
  have hc2 : 0 < q6 (pos e₂.1) (pos e₂.2) c := hc e₂ he2
  have hsum1 : q6 (pos e₁.2) c q + q6 c (pos e₁.1) q + q6 (pos e₁.1) (pos e₁.2) q =
      q6 (pos e₁.1) (pos e₁.2) c := by simp only [q6]; ring
  have hsum2 : q6 (pos e₂.2) c q + q6 c (pos e₂.1) q + q6 (pos e₂.1) (pos e₂.2) q =
      q6 (pos e₂.1) (pos e₂.2) c := by simp only [q6]; ring
  have hd1 : 0 < q6 (pos e₁.1) (pos e₁.2) c - q6 (pos e₁.1) (pos e₁.2) q := by linarith
  have hd2 : 0 < q6 (pos e₂.1) (pos e₂.2) c - q6 (pos e₂.1) (pos e₂.2) q := by linarith
  let t₁ := q6 (pos e₁.1) (pos e₁.2) c / (q6 (pos e₁.1) (pos e₁.2) c - q6 (pos e₁.1) (pos e₁.2) q)
  let t₂ := q6 (pos e₂.1) (pos e₂.2) c / (q6 (pos e₂.1) (pos e₂.2) c - q6 (pos e₂.1) (pos e₂.2) q)
  have ht1_pos : 0 < t₁ := div_pos hc1 hd1
  have ht2_pos : 0 < t₂ := div_pos hc2 hd2
  let p₁ : Point := segPt c q t₁
  let p₂ : Point := segPt c q t₂
  have hp1_seg : p₁ ∈ q96 (pos e₁.1) (pos e₁.2) := by
    let α := q6 c (pos e₁.1) q / (q6 (pos e₁.2) c q + q6 c (pos e₁.1) q)
    have hden : 0 < q6 (pos e₁.2) c q + q6 c (pos e₁.1) q := by linarith
    refine ⟨α, ⟨div_pos h1c hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
    have hden_eq : q6 (pos e₁.1) (pos e₁.2) c - q6 (pos e₁.1) (pos e₁.2) q =
        q6 (pos e₁.2) c q + q6 c (pos e₁.1) q := by linarith
    ext
    · simp only [p₁, segPt, t₁, α, hden_eq]
      field_simp [hden.ne']
      simp only [q6]; ring
    · simp only [p₁, segPt, t₁, α, hden_eq]
      field_simp [hden.ne']
      simp only [q6]; ring
  have hp2_seg : p₂ ∈ q96 (pos e₂.1) (pos e₂.2) := by
    let α := q6 c (pos e₂.1) q / (q6 (pos e₂.2) c q + q6 c (pos e₂.1) q)
    have hden : 0 < q6 (pos e₂.2) c q + q6 c (pos e₂.1) q := by linarith
    refine ⟨α, ⟨div_pos h2c hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
    have hden_eq : q6 (pos e₂.1) (pos e₂.2) c - q6 (pos e₂.1) (pos e₂.2) q =
        q6 (pos e₂.2) c q + q6 c (pos e₂.1) q := by linarith
    ext
    · simp only [p₂, segPt, t₂, α, hden_eq]
      field_simp [hden.ne']
      simp only [q6]; ring
    · simp only [p₂, segPt, t₂, α, hden_eq]
      field_simp [hden.ne']
      simp only [q6]; ring
  have hor_other : ∀ {a b : Fin n × Fin n}, a ∈ q4 C → b ∈ q4 C → a ≠ b →
      ∀ {x : Point}, x ∈ q96 (pos b.1) (pos b.2) → 0 < q6 (pos a.1) (pos a.2) x := by
    rintro a b ha hb hab _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rw [q18]
    have hm2 : 2 ≤ C.length := by have := hC.1; omega
    have hb1C : b.1 ∈ C := by obtain ⟨k, hk, _⟩ := (q7 hm2 b.1 b.2).mp hb; exact hk ▸ List.get_mem _ _
    have hb2C : b.2 ∈ C := by obtain ⟨k, _, hk⟩ := (q7 hm2 b.1 b.2).mp hb; exact hk ▸ List.get_mem _ _
    have h1 : 0 ≤ q6 (pos a.1) (pos a.2) (pos b.1) := by
      by_cases h : b.1 = a.1; · rw [h, q12]
      · by_cases h' : b.1 = a.2; · rw [h', q13]
        · exact (hconv.2 a ha b.1 hb1C h h').le
    have h2 : 0 ≤ q6 (pos a.1) (pos a.2) (pos b.2) := by
      by_cases h : b.2 = a.1; · rw [h, q12]
      · by_cases h' : b.2 = a.2; · rw [h', q13]
        · exact (hconv.2 a ha b.2 hb2C h h').le
    have hstrict : 0 < q6 (pos a.1) (pos a.2) (pos b.1) ∨ 0 < q6 (pos a.1) (pos a.2) (pos b.2) := by
      by_cases ha1 : b.1 ≠ a.1 ∧ b.1 ≠ a.2
      · exact Or.inl (hconv.2 a ha b.1 hb1C ha1.1 ha1.2)
      · by_cases ha2 : b.2 ≠ a.1 ∧ b.2 ≠ a.2
        · exact Or.inr (hconv.2 a ha b.2 hb2C ha2.1 ha2.2)
        · exfalso; push Not at ha1 ha2
          have h1' : b.1 = a.1 ∨ b.1 = a.2 := by by_cases h : b.1 = a.1; exact Or.inl h; exact Or.inr (ha1 h)
          have h2' : b.2 = a.1 ∨ b.2 = a.2 := by by_cases h : b.2 = a.1; exact Or.inl h; exact Or.inr (ha2 h)
          have hb_ne : b.1 ≠ b.2 := G.ne_of_adj (hC.2.2 b hb)
          rcases h1' with h1a | h1a <;> rcases h2' with h2b | h2b
          · exact hb_ne (h1a.trans h2b.symm)
          · exact hab (Prod.ext h1a.symm h2b.symm)
          ·
            obtain ⟨k, hk1, hk2⟩ := (q7 hm2 a.1 a.2).mp ha
            obtain ⟨l, hl1, hl2⟩ := (q7 hm2 a.2 a.1).mp (by rwa [← h1a, ← h2b])
            have hCinj := List.nodup_iff_injective_get.mp hC.2.1
            have hlk : l = ⟨(k.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := hCinj (hl1.trans hk2.symm)
            have hk_eq : (⟨(l.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = k :=
              hCinj (hl2.trans hk1.symm)
            have hval := congr_arg Fin.val hk_eq; rw [hlk] at hval; dsimp only at hval
            rw [Nat.mod_add_mod] at hval
            have hklt := k.isLt; have hm3 := hC.1
            by_cases hlt : k.val + 2 < C.length
            · rw [show k.val + 1 + 1 = k.val + 2 by omega, Nat.mod_eq_of_lt hlt] at hval; omega
            · have : k.val + 1 + 1 = (k.val + 2 - C.length) + C.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · exact hb_ne (h1a.trans h2b.symm)
    rcases hstrict with h | h <;> nlinarith
  have ho1_p2 : 0 < q6 (pos e₁.1) (pos e₁.2) p₂ := hor_other he1 he2 hne hp2_seg
  have ho2_p1 : 0 < q6 (pos e₂.1) (pos e₂.2) p₁ := hor_other he2 he1 hne.symm hp1_seg
  have hcalc1 : q6 (pos e₁.1) (pos e₁.2) p₂ = (1 - t₂ / t₁) * q6 (pos e₁.1) (pos e₁.2) c := by
    rw [show p₂ = segPt c q t₂ from rfl, q18]
    dsimp only [t₁, t₂]; field_simp [hc1.ne', hd1.ne', hd2.ne']; ring
  have hcalc2 : q6 (pos e₂.1) (pos e₂.2) p₁ = (1 - t₁ / t₂) * q6 (pos e₂.1) (pos e₂.2) c := by
    rw [show p₁ = segPt c q t₁ from rfl, q18]
    dsimp only [t₁, t₂]; field_simp [hc2.ne', hd1.ne', hd2.ne']; ring
  have hlt1 : t₂ / t₁ < 1 := by nlinarith
  have hlt2 : t₁ / t₂ < 1 := by nlinarith
  have h1 : t₂ < t₁ := (div_lt_one ht1_pos).mp hlt1
  have h2 : t₁ < t₂ := (div_lt_one ht2_pos).mp hlt2
  linarith
lemma q39 {n : ℕ} {G : SimpleGraph (Fin n)} {pos : Fin n → Point}
    {C : List (Fin n)} (hC : q60 G C) (hconv : q9 pos C)
    {c : Point} (hc : c ∈ q29 pos C) {u v : Fin n} (huv : (u, v) ∈ q4 C) :
    q141 (pos u) (pos v) c ⊆ q29 pos C := by
  intro q ⟨h1, h2, h3⟩ e he
  have hAB : 0 < q6 (pos u) (pos v) c := hc (u, v) huv
  have hsum : q6 (pos v) c q + q6 c (pos u) q + q6 (pos u) (pos v) q = q6 (pos u) (pos v) c := by
    simp only [q6]; ring
  let α := q6 (pos v) c q / q6 (pos u) (pos v) c
  let β := q6 c (pos u) q / q6 (pos u) (pos v) c
  let γ := q6 (pos u) (pos v) q / q6 (pos u) (pos v) c
  have hα : 0 < α := div_pos h2 hAB
  have hβ : 0 < β := div_pos h3 hAB
  have hγ : 0 < γ := div_pos h1 hAB
  have hq_comb : q6 (pos e.1) (pos e.2) q =
      α * q6 (pos e.1) (pos e.2) (pos u) + β * q6 (pos e.1) (pos e.2) (pos v) +
      γ * q6 (pos e.1) (pos e.2) c := by
    dsimp only [α, β, γ]; field_simp [hAB.ne']; simp only [q6]; ring
  rw [hq_comb]
  have hm2 : 2 ≤ C.length := by have := hC.1; omega
  have huC : u ∈ C := by obtain ⟨k, rfl, _⟩ := (q7 hm2 u v).mp huv; exact List.get_mem _ _
  have hvC : v ∈ C := by obtain ⟨k, _, rfl⟩ := (q7 hm2 u v).mp huv; exact List.get_mem _ _
  have hou : 0 ≤ q6 (pos e.1) (pos e.2) (pos u) := by
    by_cases ha : u = e.1; · rw [ha, q12]
    · by_cases hb : u = e.2; · rw [hb, q13]
      · exact (hconv.2 e he u huC ha hb).le
  have hov : 0 ≤ q6 (pos e.1) (pos e.2) (pos v) := by
    by_cases ha : v = e.1; · rw [ha, q12]
    · by_cases hb : v = e.2; · rw [hb, q13]
      · exact (hconv.2 e he v hvC ha hb).le
  have hoc : 0 < q6 (pos e.1) (pos e.2) c := hc e he
  nlinarith
lemma q123 {A B c : Point} (h : 0 < q6 A B c) :
    let Ce : Point := ((A.1 + B.1 + c.1) / 3, (A.2 + B.2 + c.2) / 3)
    q83 A B Ce '' stdTriUp ⊆ q141 A B c := by
  intro Ce
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have ha := abs_le.mp (show |p.1| ≤ 1 - p.2 by linarith)
  have h1 : q6 A B (q83 A B Ce p) = (p.2 / 3) * q6 A B c := by
    simp only [q6, q83, Ce]; ring
  have h2 : q6 B c (q83 A B Ce p) = ((1 - p.1 - p.2) / 2 + p.2 / 3) * q6 A B c := by
    simp only [q6, q83, Ce]; ring
  have h3 : q6 c A (q83 A B Ce p) = ((1 + p.1 - p.2) / 2 + p.2 / 3) * q6 A B c := by
    simp only [q6, q83, Ce]; ring
  refine ⟨?_, ?_, ?_⟩ <;> [rw [h1]; rw [h2]; rw [h3]] <;> nlinarith
lemma q111 {A B c : Point} (h : 0 < q6 B A c) :
    let Ce : Point := ((A.1 + B.1 + c.1) / 3, (A.2 + B.2 + c.2) / 3)
    q83 A B Ce '' stdTriUp ⊆ q141 B A c := by
  intro Ce
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have ha := abs_le.mp (show |p.1| ≤ 1 - p.2 by linarith)
  have h1 : q6 B A (q83 A B Ce p) = (p.2 / 3) * q6 B A c := by
    simp only [q6, q83, Ce]; ring
  have h2 : q6 A c (q83 A B Ce p) = ((1 + p.1 - p.2) / 2 + p.2 / 3) * q6 B A c := by
    simp only [q6, q83, Ce]; ring
  have h3 : q6 c B (q83 A B Ce p) = ((1 - p.1 - p.2) / 2 + p.2 / 3) * q6 B A c := by
    simp only [q6, q83, Ce]; ring
  refine ⟨?_, ?_, ?_⟩ <;> [rw [h1]; rw [h2]; rw [h3]] <;> nlinarith
lemma q93 {n : ℕ} {G : SimpleGraph (Fin n)} (h3 : q44 G)
    (D : q10 G) (e₀ : Edge G) : q152 G e₀ := by
  have hnoiso : ∀ w : Fin n, ∃ z : Fin n, G.Adj w z := fun w => by
    have hdeg := q35 h3 w
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun z => G.Adj w z).card)
    exact ⟨z, (Finset.mem_filter.mp hz).2⟩
  have he0_face := q55 D e₀.2.2
  have hbuild : ∀ (i₀ : Fin D.inner.length) (fwd : Bool),
      (if fwd then (e₀.val.1, e₀.val.2) else (e₀.val.2, e₀.val.1)) ∈ q4 (D.inner.get i₀) →
      q152 G e₀ := by
    intro i₀ fwd hmem0
    let F₀ := D.inner.get i₀
    have hF0_cyc := D.inner_cyc F₀ (List.get_mem _ i₀)
    have hF0_conv := D.inner_conv F₀ (List.get_mem _ i₀)
    let c₀ := q53 D.pos F₀
    have hc0_open : c₀ ∈ q29 D.pos F₀ := q34 hF0_cyc hF0_conv
    let u0 := if fwd then e₀.val.1 else e₀.val.2
    let v0 := if fwd then e₀.val.2 else e₀.val.1
    have hmem0' : (u0, v0) ∈ q4 F₀ := by
      dsimp only [u0, v0, F₀]; cases fwd <;> exact hmem0
    let A := D.pos u0
    let B := D.pos v0
    have hor0 : 0 < q6 A B c₀ := hc0_open (u0, v0) hmem0'
    let post : Point → Point := if fwd then id else triFlip
    have hpost_cont : Continuous post := by dsimp only [post]; split_ifs <;> [exact continuous_id; exact q170]
    have hpost_inj : Function.Injective post := by dsimp only [post]; split_ifs <;> [exact Function.injective_id; exact q192]
    have hpost_open : ∀ {q}, q ∈ stdTriOpen → post q ∈ stdTriOpen := fun {q} hq => by
      dsimp only [post]; split_ifs; exact hq; exact q174 hq
    let ψ : Point → Point := fun q => post (q143 (q68 A B c₀ q))
    have hnot_closed : ∀ q : Point, q ∉ q29 D.pos F₀ → (∀ t ∈ Icc (0 : ℝ) 1, q ≠ segPt A B t) →
        q68 A B c₀ q ∉ stdTriClosed := by
      intro q hq_poly hq_seg hcl
      rw [q110 hor0] at hcl
      rcases eq_or_lt_of_le hcl.1 with h0 | hpos
      ·
        have hsum : q6 B c₀ q + q6 c₀ A q + q6 A B q = q6 A B c₀ := by simp only [q6]; ring
        let t := q6 c₀ A q / q6 A B c₀
        have ht0 : 0 ≤ t := div_nonneg hcl.2.2 hor0.le
        have ht1 : t ≤ 1 := (div_le_one hor0).mpr (by linarith)
        have hq_eq : q = segPt A B t := by
          ext
          · simp only [segPt, t]; field_simp [hor0.ne']
            have hlin : (q6 A B c₀ - q6 c₀ A q) * A.1 + q6 c₀ A q * B.1 = q.1 * q6 A B c₀ + (A.1 - c₀.1) * q6 A B q := by
              simp only [q6]; ring
            rw [← h0] at hlin; linarith
          · simp only [segPt, t]; field_simp [hor0.ne']
            have hlin : (q6 A B c₀ - q6 c₀ A q) * A.2 + q6 c₀ A q * B.2 = q.2 * q6 A B c₀ + (A.2 - c₀.2) * q6 A B q := by
              simp only [q6]; ring
            rw [← h0] at hlin; linarith
        exact hq_seg t ⟨ht0, ht1⟩ hq_eq
      ·
        apply hq_poly
        intro e he
        have hsum : q6 B c₀ q + q6 c₀ A q + q6 A B q = q6 A B c₀ := by simp only [q6]; ring
        let α := q6 B c₀ q / q6 A B c₀
        let β := q6 c₀ A q / q6 A B c₀
        let γ := q6 A B q / q6 A B c₀
        have hα : 0 ≤ α := div_nonneg hcl.2.1 hor0.le
        have hβ : 0 ≤ β := div_nonneg hcl.2.2 hor0.le
        have hγ : 0 < γ := div_pos hpos hor0
        have hq_comb : q6 (D.pos e.1) (D.pos e.2) q =
            α * q6 (D.pos e.1) (D.pos e.2) A + β * q6 (D.pos e.1) (D.pos e.2) B +
            γ * q6 (D.pos e.1) (D.pos e.2) c₀ := by
          dsimp only [α, β, γ]; field_simp [hor0.ne']; simp only [q6]; ring
        rw [hq_comb]
        have hm2 : 2 ≤ F₀.length := by have := hF0_cyc.1; omega
        have huF : u0 ∈ F₀ := by obtain ⟨k, hk, _⟩ := (q7 hm2 u0 v0).mp hmem0'; exact hk ▸ List.get_mem _ _
        have hvF : v0 ∈ F₀ := by obtain ⟨k, _, hk⟩ := (q7 hm2 u0 v0).mp hmem0'; exact hk ▸ List.get_mem _ _
        have hoA : 0 ≤ q6 (D.pos e.1) (D.pos e.2) A := by
          by_cases ha : u0 = e.1; · rw [show A = D.pos u0 from rfl, ha, q12]
          · by_cases hb : u0 = e.2; · rw [show A = D.pos u0 from rfl, hb, q13]
            · exact (hF0_conv.2 e he u0 huF ha hb).le
        have hoB : 0 ≤ q6 (D.pos e.1) (D.pos e.2) B := by
          by_cases ha : v0 = e.1; · rw [show B = D.pos v0 from rfl, ha, q12]
          · by_cases hb : v0 = e.2; · rw [show B = D.pos v0 from rfl, hb, q13]
            · exact (hF0_conv.2 e he v0 hvF ha hb).le
        have hoc : 0 < q6 (D.pos e.1) (D.pos e.2) c₀ := hc0_open e he
        nlinarith
    have hnot_O : ∀ q : Point, q ∉ q29 D.pos F₀ → q68 A B c₀ q ≠ (0, 1 / 3) := fun q hq h => by
      have htri : q ∈ q141 A B c₀ := by
        have hq_eq : q = q83 A B c₀ (0, 1 / 3) := by rw [← h, q140 hor0.ne']
        rw [hq_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [q108]; linarith
        · rw [q109]; linarith
        · rw [q156]; linarith
      exact hq (q39 hF0_cyc hF0_conv hc0_open hmem0' htri)
    have hdisj_tri_closed : ∀ (j : Fin D.inner.length) (u v : Fin n),
        (u, v) ∈ q4 (D.inner.get j) →
        (j ≠ i₀ ∨ (u, v) ≠ (u0, v0)) →
        ∀ q ∈ q141 (D.pos u) (D.pos v) (q53 D.pos (D.inner.get j)),
          q68 A B c₀ q ∉ stdTriClosed := by
      intro j u v huv hne q hq hcl
      have hj_cyc := D.inner_cyc _ (List.get_mem _ j)
      have hj_conv := D.inner_conv _ (List.get_mem _ j)
      have hcj := q34 hj_cyc hj_conv
      have hq_poly : q ∈ q29 D.pos (D.inner.get j) := q39 hj_cyc hj_conv hcj huv hq
      rw [q110 hor0] at hcl
      have hopen_tri : IsOpen (q141 (D.pos u) (D.pos v) (q53 D.pos (D.inner.get j))) := by
        unfold q141
        exact (isOpen_lt continuous_const (show Continuous fun q : Point => q6 (D.pos u) (D.pos v) q by unfold q6; fun_prop)).inter
          ((isOpen_lt continuous_const (show Continuous fun q : Point => q6 (D.pos v) (q53 D.pos (D.inner.get j)) q by unfold q6; fun_prop)).inter
            (isOpen_lt continuous_const (show Continuous fun q : Point => q6 (q53 D.pos (D.inner.get j)) (D.pos u) q by unfold q6; fun_prop)))
      let O_tri : Point := ((A.1 + B.1 + c₀.1) / 3, (A.2 + B.2 + c₀.2) / 3)
      have hcont : Continuous (segPt q O_tri) := q92 q O_tri
      have h0 : segPt q O_tri 0 ∈ q141 (D.pos u) (D.pos v) (q53 D.pos (D.inner.get j)) := by
        rwa [q85]
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hopen_tri.preimage hcont) 0 h0
      let t := min (δ / 2) (1 / 2)
      have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hq'_tri : segPt q O_tri t ∈ q141 (D.pos u) (D.pos v) (q53 D.pos (D.inner.get j)) :=
        hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      have ho_O1 : q6 A B O_tri = q6 A B c₀ / 3 := by simp only [q6, O_tri]; ring
      have ho_O2 : q6 B c₀ O_tri = q6 A B c₀ / 3 := by simp only [q6, O_tri]; ring
      have ho_O3 : q6 c₀ A O_tri = q6 A B c₀ / 3 := by simp only [q6, O_tri]; ring
      have hq'_tri0 : segPt q O_tri t ∈ q141 A B c₀ := by
        refine ⟨?_, ?_, ?_⟩
        · rw [q18, ho_O1]; nlinarith [hcl.1]
        · rw [q18, ho_O2]; nlinarith [hcl.2.1]
        · rw [q18, ho_O3]; nlinarith [hcl.2.2]
      by_cases hji : j = i₀
      · subst hji
        have hene : (u, v) ≠ (u0, v0) := hne.resolve_left (not_not.mpr rfl)
        exact Set.disjoint_left.mp (q43 hF0_cyc hF0_conv hc0_open huv hmem0' hene)
          hq'_tri hq'_tri0
      · exact Set.disjoint_left.mp (q38 D hji)
          (q39 hj_cyc hj_conv hcj huv hq'_tri)
          (q39 hF0_cyc hF0_conv hc0_open hmem0' hq'_tri0)
    have hψ_e0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ (segPt (D.pos e₀.val.1) (D.pos e₀.val.2) t) = (2 * t - 1, 0) := by
      intro t ht
      dsimp only [ψ, post, A, B, u0, v0]
      cases fwd with
      | true =>
        simp only [↓reduceIte, id]
        have hne0 : q6 (D.pos e₀.val.1) (D.pos e₀.val.2) c₀ ≠ 0 := by simpa [A, B, u0, v0] using hor0.ne'
        have h1 : segPt (D.pos e₀.val.1) (D.pos e₀.val.2) t = q83 (D.pos e₀.val.1) (D.pos e₀.val.2) c₀ (2 * t - 1, 0) :=
          (q139 _ _ _ t).symm
        rw [h1, q149 hne0, q151 ht]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne0 : q6 (D.pos e₀.val.2) (D.pos e₀.val.1) c₀ ≠ 0 := by simpa [A, B, u0, v0] using hor0.ne'
        have h1 : segPt (D.pos e₀.val.1) (D.pos e₀.val.2) t =
            q83 (D.pos e₀.val.2) (D.pos e₀.val.1) c₀ (2 * (1 - t) - 1, 0) := by
          rw [q139]; ext <;> simp only [segPt] <;> ring
        rw [h1, q149 hne0, q151 ⟨by linarith [ht.2], by linarith [ht.1]⟩]
        ext <;> (simp [triFlip]; try ring)
    have hψ_v1 : ψ (D.pos e₀.val.1) = (-1, 0) := by
      have := hψ_e0 0 ⟨le_rfl, zero_le_one⟩; rw [q85] at this; simpa using this
    have hψ_v2 : ψ (D.pos e₀.val.2) = (1, 0) := by
      have := hψ_e0 1 ⟨zero_le_one, le_rfl⟩; rw [q126] at this; convert this using 1; ext <;> norm_num
    let vMap : Fin n → Point := fun w => ψ (D.pos w)
    let pMap : Edge G → ℝ → Point := fun e t =>
      if e = e₀ then (2 * t - 1, 0) else ψ (segPt (D.pos e.val.1) (D.pos e.val.2) t)
    have he_face : ∀ e : Edge G, ∃ (j : Fin D.inner.length) (s : Bool),
        (if s then (e.val.1, e.val.2) else (e.val.2, e.val.1)) ∈ q4 (D.inner.get j) := fun e => by
      rcases q55 D e.2.2 with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, true, hj⟩
      · exact ⟨j, false, hj⟩
    let jOf : Edge G → Fin D.inner.length := fun e => Classical.choose (he_face e)
    let sOf : Edge G → Bool := fun e => Classical.choose (Classical.choose_spec (he_face e))
    have hjs_mem : ∀ e : Edge G,
        (if sOf e then (e.val.1, e.val.2) else (e.val.2, e.val.1)) ∈ q4 (D.inner.get (jOf e)) :=
      fun e => Classical.choose_spec (Classical.choose_spec (he_face e))
    let apexOf : Edge G → Point := fun e =>
      let a := D.pos e.val.1; let b := D.pos e.val.2
      let c := q53 D.pos (D.inner.get (jOf e))
      ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)
    let frameMap : (e : Edge G) → e ≠ e₀ → Point → Point := fun e _ p =>
      ψ (q83 (D.pos e.val.1) (D.pos e.val.2) (apexOf e) p)
    have hv_not_poly : ∀ w : Fin n, D.pos w ∉ q29 D.pos F₀ := fun w => by
      obtain ⟨z, hwz⟩ := hnoiso w
      exact q124 D hwz i₀
    have hseg_not_poly : ∀ (e : Edge G) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        segPt (D.pos e.val.1) (D.pos e.val.2) t ∉ q29 D.pos F₀ := by
      intro e t ⟨ht0, ht1⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · rw [q85]; exact hv_not_poly e.val.1
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · rw [q126]; exact hv_not_poly e.val.2
        · exact Set.disjoint_left.mp (q25 D e.2.2 i₀) ⟨t, ⟨ht0', ht1'⟩, rfl⟩
    have hsegAB_eq : ∀ q : Point, (∃ t ∈ Icc (0 : ℝ) 1, q = segPt A B t) ↔
        q = D.pos e₀.val.1 ∨ q = D.pos e₀.val.2 ∨ q ∈ q96 (D.pos e₀.val.1) (D.pos e₀.val.2) := by
      intro q
      have hsym : (∃ t ∈ Icc (0 : ℝ) 1, q = segPt A B t) ↔
          ∃ t ∈ Icc (0 : ℝ) 1, q = segPt (D.pos e₀.val.1) (D.pos e₀.val.2) t := by
        dsimp only [A, B, u0, v0]; cases fwd
        · constructor <;> rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ <;>
            exact ⟨1 - t, ⟨by linarith, by linarith⟩, by ext <;> simp [segPt] <;> ring⟩
        · rfl
      rw [hsym]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rcases eq_or_lt_of_le ht0 with rfl | ht0'
        · left; rw [q85]
        · rcases eq_or_lt_of_le ht1 with rfl | ht1'
          · right; left; rw [q126]
          · right; right; exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩
      · rintro (rfl | rfl | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (q85 _ _).symm⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, (q126 _ _).symm⟩
        · exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
    have hψ_inj : ∀ {q₁ q₂ : Point}, q68 A B c₀ q₁ ≠ (0, 1 / 3) →
        q68 A B c₀ q₂ ≠ (0, 1 / 3) → ψ q₁ = ψ q₂ → q₁ = q₂ := by
      intro q₁ q₂ h1 h2 heq
      exact q190 hor0.ne' (q191 h1 h2 (hpost_inj heq))
    have hframe_triOpen : ∀ (e : Edge G),
        q83 (D.pos e.val.1) (D.pos e.val.2) (apexOf e) '' stdTriUp ⊆
          let c := q53 D.pos (D.inner.get (jOf e))
          if sOf e then q141 (D.pos e.val.1) (D.pos e.val.2) c
          else q141 (D.pos e.val.2) (D.pos e.val.1) c := by
      intro e
      have hmem := hjs_mem e
      have hcj := q34 (D.inner_cyc _ (List.get_mem _ (jOf e))) (D.inner_conv _ (List.get_mem _ (jOf e)))
      dsimp only [apexOf]
      cases hs : sOf e
      · rw [hs] at hmem; simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
        exact q111 (hcj _ hmem)
      · rw [hs] at hmem; simp only [↓reduceIte] at hmem ⊢
        exact q123 (hcj _ hmem)
    have hje_ne_e0 : ∀ (e : Edge G), e ≠ e₀ →
        jOf e ≠ i₀ ∨ (if sOf e then (e.val.1, e.val.2) else (e.val.2, e.val.1)) ≠ (u0, v0) := by
      intro e hne; right; intro heq
      apply hne; apply Subtype.ext
      have h1 := e.2.1; have h2 := e₀.2.1
      dsimp only [u0, v0] at heq
      cases hs : sOf e <;> cases hfwd : fwd <;> simp only [hs, hfwd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      · exact Prod.ext heq.2 heq.1
      · rcases heq with ⟨ha, hb⟩; rw [ha, hb] at h1; exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · rcases heq with ⟨ha, hb⟩; rw [ha, hb] at h1; exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact Prod.ext heq.1 heq.2
    have hframe_not_O : ∀ (e : Edge G) (hne : e ≠ e₀) (p : Point), p ∈ stdTriClosed →
        q68 A B c₀ (q83 (D.pos e.val.1) (D.pos e.val.2) (apexOf e) p) ≠ (0, 1 / 3) := by
      intro e hne p hp
      rcases eq_or_lt_of_le hp.1 with h0 | hpos
      ·
        have ha := abs_le.mp (show |p.1| ≤ 1 by linarith [hp.2])
        let t := (p.1 + 1) / 2
        have hp_eq : p = (2 * t - 1, 0) := by ext <;> (simp [t, ← h0]; try ring)
        rw [hp_eq, q139]
        exact hnot_O _ (hseg_not_poly e t ⟨by dsimp only [t]; linarith [ha.1], by dsimp only [t]; linarith [ha.2]⟩)
      · have hup : p ∈ stdTriUp := ⟨hpos, hp.2⟩
        have htri := hframe_triOpen e ⟨p, hup, rfl⟩
        have hnotcl : q68 A B c₀ (q83 (D.pos e.val.1) (D.pos e.val.2) (apexOf e) p) ∉ stdTriClosed := by
          have hmem := hjs_mem e
          have hne_pair := hje_ne_e0 e hne
          cases hs : sOf e
          · rw [hs] at htri hmem hne_pair; dsimp only at htri hmem hne_pair
            exact hdisj_tri_closed (jOf e) e.val.2 e.val.1 hmem hne_pair _ htri
          · rw [hs] at htri hmem hne_pair; dsimp only at htri hmem hne_pair
            exact hdisj_tri_closed (jOf e) e.val.1 e.val.2 hmem hne_pair _ htri
        intro hO
        apply hnotcl; rw [hO]; simp [stdTriClosed]; norm_num
    refine ⟨vMap, pMap, frameMap, ?_, hψ_v1, hψ_v2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      intro w₁ w₂ heq
      exact D.pos_inj (hψ_inj (hnot_O _ (hv_not_poly w₁)) (hnot_O _ (hv_not_poly w₂)) heq)
    ·
      intro w hw1 hw2
      obtain ⟨z, hwz⟩ := hnoiso w
      refine hpost_open (q71 (hnot_closed (D.pos w) (hv_not_poly w) fun t ht heq => ?_))
      rcases (hsegAB_eq (D.pos w)).mp ⟨t, ht, heq⟩ with h1 | h2 | hopen
      · exact hw1 (D.pos_inj h1)
      · exact hw2 (D.pos_inj h2)
      · exact q21 D e₀.2.2 hwz hopen
    ·
      funext t; simp [pMap]
    ·
      intro e
      by_cases he0 : e = e₀
      · subst he0
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [pMap, ↓reduceIte]; exact (by fun_prop : Continuous fun t : ℝ => (2 * t - 1, (0 : ℝ))).continuousOn
        · intro t₁ _ t₂ _ heq; simp only [pMap, ↓reduceIte, Prod.mk.injEq] at heq; linarith
        · simp [pMap, vMap, hψ_v1]
        · simp [pMap, vMap, hψ_v2]; norm_num
        · rw [Set.disjoint_left]; rintro q ⟨t, ⟨ht0, ht1⟩, h1⟩ ⟨w, h2⟩
          simp only [pMap, ↓reduceIte] at h1
          have heq : ψ (segPt (D.pos e.val.1) (D.pos e.val.2) t) = ψ (D.pos w) := by
            rw [hψ_e0 t ⟨ht0.le, ht1.le⟩, h1, ← h2]
          have hpos_eq := hψ_inj (hnot_O _ (hseg_not_poly e t ⟨ht0.le, ht1.le⟩)) (hnot_O _ (hv_not_poly w)) heq
          obtain ⟨z, hwz⟩ := hnoiso w
          exact q21 D e.2.2 hwz ⟨t, ⟨ht0, ht1⟩, hpos_eq⟩
      · have hp_eq : pMap e = fun t => ψ (segPt (D.pos e.val.1) (D.pos e.val.2) t) := by funext t; simp [pMap, he0]
        rw [hp_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact hpost_cont.continuousOn.comp
            (q138.comp ((q134 A B c₀).comp (q92 _ _)).continuousOn
              (fun t ht => hnot_O _ (hseg_not_poly e t ht)))
            (fun _ _ => Set.mem_univ _)
        · intro t₁ ht1 t₂ ht2 heq
          have hseg := hψ_inj (hnot_O _ (hseg_not_poly e t₁ ht1)) (hnot_O _ (hseg_not_poly e t₂ ht2)) heq
          exact q157 (fun h => ne_of_lt e.2.1 (D.pos_inj h)) hseg
        · dsimp only [vMap]; rw [q85]
        · dsimp only [vMap]; rw [q126]
        · rw [Set.disjoint_left]; rintro q ⟨t, ⟨ht0, ht1⟩, h1⟩ ⟨w, h2⟩
          have hpos_eq := hψ_inj (hnot_O _ (hseg_not_poly e t ⟨ht0.le, ht1.le⟩)) (hnot_O _ (hv_not_poly w)) (h1.trans h2.symm)
          obtain ⟨z, hwz⟩ := hnoiso w
          exact q21 D e.2.2 hwz ⟨t, ⟨ht0, ht1⟩, hpos_eq⟩
    ·
      intro e hne
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [pMap, if_neg hne]
      refine hpost_open (q71 (hnot_closed _ (hseg_not_poly e t ⟨ht0.le, ht1.le⟩) fun s hs heq => ?_))
      rcases (hsegAB_eq _).mp ⟨s, hs, heq⟩ with h1 | h2 | hopen
      · obtain ⟨z, hz⟩ := hnoiso e₀.val.1
        exact q21 D e.2.2 hz ⟨t, ⟨ht0, ht1⟩, h1⟩
      · obtain ⟨z, hz⟩ := hnoiso e₀.val.2
        exact q21 D e.2.2 hz ⟨t, ⟨ht0, ht1⟩, h2⟩
      · exact Set.disjoint_left.mp (q106 D hne) ⟨t, ⟨ht0, ht1⟩, rfl⟩ hopen
    ·
      intro e₁ e₂ hne
      rw [Set.disjoint_left]
      rintro q ⟨t₁, ht1, h1⟩ ⟨t₂, ht2, h2⟩
      have hψ1 : ψ (segPt (D.pos e₁.val.1) (D.pos e₁.val.2) t₁) = q := by
        by_cases h : e₁ = e₀
        · subst h; rw [hψ_e0 t₁ ⟨ht1.1.le, ht1.2.le⟩]; simpa [pMap] using h1
        · simpa [pMap, h] using h1
      have hψ2 : ψ (segPt (D.pos e₂.val.1) (D.pos e₂.val.2) t₂) = q := by
        by_cases h : e₂ = e₀
        · subst h; rw [hψ_e0 t₂ ⟨ht2.1.le, ht2.2.le⟩]; simpa [pMap] using h2
        · simpa [pMap, h] using h2
      have hpt := hψ_inj (hnot_O _ (hseg_not_poly e₁ t₁ ⟨ht1.1.le, ht1.2.le⟩))
        (hnot_O _ (hseg_not_poly e₂ t₂ ⟨ht2.1.le, ht2.2.le⟩)) (hψ1.trans hψ2.symm)
      exact Set.disjoint_left.mp (q106 D hne) ⟨t₁, ht1, rfl⟩ ⟨t₂, ht2, hpt.symm⟩
    ·
      intro e hne
      have hor_apex : q6 (D.pos e.val.1) (D.pos e.val.2) (apexOf e) ≠ 0 := by
        have hmem := hjs_mem e
        have hcj := q34 (D.inner_cyc _ (List.get_mem _ (jOf e))) (D.inner_conv _ (List.get_mem _ (jOf e)))
        have h3eq : q6 (D.pos e.val.1) (D.pos e.val.2) (apexOf e) =
            q6 (D.pos e.val.1) (D.pos e.val.2) (q53 D.pos (D.inner.get (jOf e))) / 3 := by
          simp only [q6, apexOf]; ring
        rw [h3eq]
        cases hs : sOf e
        · rw [hs] at hmem; simp only [Bool.false_eq_true, ↓reduceIte] at hmem
          have hpos : 0 < q6 (D.pos e.val.2) (D.pos e.val.1) (q53 D.pos (D.inner.get (jOf e))) := hcj _ hmem
          rw [q57] at hpos; linarith
        · rw [hs] at hmem; simp only [↓reduceIte] at hmem
          have hpos : 0 < q6 (D.pos e.val.1) (D.pos e.val.2) (q53 D.pos (D.inner.get (jOf e))) := hcj _ hmem
          linarith
      have hup_poly : q83 (D.pos e.val.1) (D.pos e.val.2) (apexOf e) '' stdTriUp ⊆
          q29 D.pos (D.inner.get (jOf e)) := by
        intro q hq
        have htri := hframe_triOpen e hq
        have hmem := hjs_mem e
        have hj_cyc := D.inner_cyc _ (List.get_mem _ (jOf e))
        have hj_conv := D.inner_conv _ (List.get_mem _ (jOf e))
        have hcj := q34 hj_cyc hj_conv
        cases hs : sOf e
        · rw [hs] at htri hmem; dsimp only at htri hmem
          exact q39 hj_cyc hj_conv hcj hmem htri
        · rw [hs] at htri hmem; dsimp only at htri hmem
          exact q39 hj_cyc hj_conv hcj hmem htri
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        exact hpost_cont.continuousOn.comp
          (q138.comp ((q134 A B c₀).comp (q175 _ _ _)).continuousOn
            (fun p hp => hframe_not_O e hne p hp))
          (fun _ _ => Set.mem_univ _)
      ·
        intro p₁ hp1 p₂ hp2 heq
        have haff := hψ_inj (hframe_not_O e hne p₁ hp1) (hframe_not_O e hne p₂ hp2) heq
        exact q193 hor_apex haff
      ·
        intro t _
        simp only [frameMap, pMap, if_neg hne, q139]
      ·
        rintro _ ⟨p, hp, rfl⟩
        have htri := hframe_triOpen e ⟨p, hp, rfl⟩
        have hmem := hjs_mem e
        have hne_pair := hje_ne_e0 e hne
        refine hpost_open (q71 ?_)
        cases hs : sOf e
        · rw [hs] at htri hmem hne_pair; dsimp only at htri hmem hne_pair
          exact hdisj_tri_closed (jOf e) e.val.2 e.val.1 hmem hne_pair _ htri
        · rw [hs] at htri hmem hne_pair; dsimp only at htri hmem hne_pair
          exact hdisj_tri_closed (jOf e) e.val.1 e.val.2 hmem hne_pair _ htri
      ·
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨w, heq⟩
        have hpt := hψ_inj (hframe_not_O e hne p (q75 hp)) (hnot_O _ (hv_not_poly w)) heq.symm
        obtain ⟨z, hwz⟩ := hnoiso w
        exact q124 D hwz (jOf e) (hpt ▸ hup_poly ⟨p, hp, rfl⟩)
      ·
        intro f
        rw [Set.disjoint_left]; rintro q ⟨p, hp, rfl⟩ ⟨t, ht, hft⟩
        have hψf : ψ (segPt (D.pos f.val.1) (D.pos f.val.2) t) = frameMap e hne p := by
          by_cases hf0 : f = e₀
          · subst hf0; rw [hψ_e0 t ⟨ht.1.le, ht.2.le⟩]; simpa [pMap] using hft
          · simpa [pMap, hf0] using hft
        have hpt := hψ_inj (hnot_O _ (hseg_not_poly f t ⟨ht.1.le, ht.2.le⟩))
          (hframe_not_O e hne p (q75 hp)) hψf
        exact Set.disjoint_left.mp (q25 D f.2.2 (jOf e)) ⟨t, ht, rfl⟩ (hpt ▸ hup_poly ⟨p, hp, rfl⟩)
    ·
      intro e₁ hne1 e₂ hne2 hne12
      rw [Set.disjoint_left]; rintro _ ⟨p₁, hp1, rfl⟩ ⟨p₂, hp2, heq⟩
      have hpt := hψ_inj (hframe_not_O e₂ hne2 p₂ (q75 hp2))
        (hframe_not_O e₁ hne1 p₁ (q75 hp1)) heq
      have htri1 := hframe_triOpen e₁ ⟨p₁, hp1, rfl⟩
      have htri2 := hframe_triOpen e₂ ⟨p₂, hp2, rfl⟩
      rw [hpt] at htri2
      by_cases hj : jOf e₁ = jOf e₂
      ·
        have hm1 := hjs_mem e₁; have hm2 := hjs_mem e₂
        rw [← hj] at hm2 htri2
        have hcyc := D.inner_cyc _ (List.get_mem _ (jOf e₁))
        have hconv := D.inner_conv _ (List.get_mem _ (jOf e₁))
        have hcj := q34 hcyc hconv
        have he_pair_ne : (if sOf e₁ then (e₁.val.1, e₁.val.2) else (e₁.val.2, e₁.val.1)) ≠
            (if sOf e₂ then (e₂.val.1, e₂.val.2) else (e₂.val.2, e₂.val.1)) := by
          intro heqp; apply hne12; apply Subtype.ext
          have h1 := e₁.2.1; have h2 := e₂.2.1
          cases hs1 : sOf e₁ <;> cases hs2 : sOf e₂ <;> simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heqp
          · exact Prod.ext heqp.2 heqp.1
          · rcases heqp with ⟨ha, hb⟩; rw [ha, hb] at h1; exact absurd (lt_trans h1 h2) (lt_irrefl _)
          · rcases heqp with ⟨ha, hb⟩; rw [ha, hb] at h1; exact absurd (lt_trans h1 h2) (lt_irrefl _)
          · exact Prod.ext heqp.1 heqp.2
        cases hs1 : sOf e₁ <;> cases hs2 : sOf e₂
        · rw [hs1] at htri1 hm1 he_pair_ne; rw [hs2] at htri2 hm2 he_pair_ne; dsimp only at *
          exact Set.disjoint_left.mp (q43 hcyc hconv hcj hm1 hm2 he_pair_ne) htri1 htri2
        · rw [hs1] at htri1 hm1 he_pair_ne; rw [hs2] at htri2 hm2 he_pair_ne; dsimp only at *
          exact Set.disjoint_left.mp (q43 hcyc hconv hcj hm1 hm2 he_pair_ne) htri1 htri2
        · rw [hs1] at htri1 hm1 he_pair_ne; rw [hs2] at htri2 hm2 he_pair_ne; dsimp only at *
          exact Set.disjoint_left.mp (q43 hcyc hconv hcj hm1 hm2 he_pair_ne) htri1 htri2
        · rw [hs1] at htri1 hm1 he_pair_ne; rw [hs2] at htri2 hm2 he_pair_ne; dsimp only at *
          exact Set.disjoint_left.mp (q43 hcyc hconv hcj hm1 hm2 he_pair_ne) htri1 htri2
      ·
        have hpoly1 : q83 (D.pos e₁.val.1) (D.pos e₁.val.2) (apexOf e₁) p₁ ∈ q29 D.pos (D.inner.get (jOf e₁)) := by
          have hm1 := hjs_mem e₁
          have hcyc := D.inner_cyc _ (List.get_mem _ (jOf e₁))
          have hconv := D.inner_conv _ (List.get_mem _ (jOf e₁))
          have hcj := q34 hcyc hconv
          cases hs1 : sOf e₁ <;> (rw [hs1] at htri1 hm1; dsimp only at *; exact q39 hcyc hconv hcj hm1 htri1)
        have hpoly2 : q83 (D.pos e₁.val.1) (D.pos e₁.val.2) (apexOf e₁) p₁ ∈ q29 D.pos (D.inner.get (jOf e₂)) := by
          have hm2 := hjs_mem e₂
          have hcyc := D.inner_cyc _ (List.get_mem _ (jOf e₂))
          have hconv := D.inner_conv _ (List.get_mem _ (jOf e₂))
          have hcj := q34 hcyc hconv
          cases hs2 : sOf e₂ <;> (rw [hs2] at htri2 hm2; dsimp only at *; exact q39 hcyc hconv hcj hm2 htri2)
        exact Set.disjoint_left.mp (q38 D hj) hpoly1 hpoly2
  rcases he0_face with ⟨i₀, hi₀⟩ | ⟨i₀, hi₀⟩
  · exact hbuild i₀ true hi₀
  · exact hbuild i₀ false hi₀
theorem h3_proof : OMA.R_mo_120211_R1.H3 := by
  intro P hP_con hP_obs n G h3 hPG e₀
  have hP_con' : ∀ {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {x y : Fin (m + 1)} (hxy : G.Adj x y),
      P G → P (q11 G hxy) := by
    intro m G x y hxy hG
    exact hP_con m G (q11 G hxy) x y (q14 (G.ne_of_adj hxy)) hxy
      (q5 (G.ne_of_adj hxy)) (fun a b => Iff.rfl) hG
  have hP_obs' : ∀ {m : ℕ} {G : SimpleGraph (Fin m)} (x y : Fin m) (C : List (Fin m)),
      P G → G.Adj x y → q60 G C → x ∉ C → y ∉ C →
      (∀ a b c : Fin C.length, a ≠ b → b ≠ c → a ≠ c → G.Adj x (C.get a) → G.Adj x (C.get b) → G.Adj x (C.get c) →
        G.Adj y (C.get a) → G.Adj y (C.get b) → ¬ G.Adj y (C.get c)) ∧
      (∀ a b c d : Fin C.length, q183 a b c d → G.Adj x (C.get a) → G.Adj x (C.get c) → G.Adj y (C.get b) → ¬ G.Adj y (C.get d)) := by
    intro m G x y C hG hxy hC hxC hyC
    have hcadj : ∀ (i : Fin C.length) (h : (i.1 + 1) % C.length < C.length),
        G.Adj (C.get i) (C.get ⟨(i.1 + 1) % C.length, h⟩) := by
      intro i h
      have hmem : (C.get i, C.get ⟨(i.1 + 1) % C.length, h⟩) ∈ q4 C :=
        (q7 (by have := hC.1; omega) _ _).mpr ⟨i, rfl, rfl⟩
      exact hC.2.2 _ hmem
    have h := hP_obs m G x y C hG hxy hC.1 hC.2.1 hcadj hxC hyC
    exact ⟨h.1, fun a b c d hord => h.2 a b c d hord.1 hord.2.1 hord.2.2⟩
  obtain ⟨D⟩ := q115 P hP_con' hP_obs' n G h3 hPG
  exact ⟨q93 h3 D e₀, q102 D e₀⟩
end MO120211
theorem OMA.solution : OMA.R_mo_120211_R1.H3 := MO120211.h3_proof
