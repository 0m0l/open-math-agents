import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R2

/-!
# Integral circulation with capacities [1, 2]

Proof of `OMA.R_opg_3_flow_conjecture_R2_H2_R2.H2` by residual augmenting walks.
-/

namespace OMA.P_opg_3_flow_R2_H2_R2_H2

private def flowVal {E : Type} (f : E → Bool) (e : E) : ℤ :=
  if f e then 2 else 1

private lemma zk {E : Type} (f : E → Bool) (e : E) :
    1 ≤ flowVal f e ∧ flowVal f e ≤ 2 := by
  unfold flowVal
  cases f e <;> norm_num

private def delta {V E : Type} [Fintype E] [DecidableEq V]
    (src dst : E → V) (f : E → Bool) (v : V) : ℤ :=
  ∑ e : E, ((if dst e = v then flowVal f e else 0) - (if src e = v then flowVal f e else 0))

private lemma zg {V E : Type} [Fintype E] [DecidableEq V]
    (src dst : E → V) (f : E → Bool) (v : V) :
    delta src dst f v = 0 ↔
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), flowVal f e) =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), flowVal f e := by
  unfold delta
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp only [Finset.sum_filter]

private lemma zd {V E : Type} [Fintype E] [DecidableEq V]
    (src dst : E → V) (f : E → Bool) (A : Finset V) :
    ∑ v ∈ A, delta src dst f v =
      (∑ e ∈ Finset.univ.filter (fun e => src e ∉ A ∧ dst e ∈ A), flowVal f e) -
        ∑ e ∈ Finset.univ.filter (fun e => src e ∈ A ∧ dst e ∉ A), flowVal f e := by
  unfold delta
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : src e ∈ A <;> by_cases hd : dst e ∈ A <;> simp [hs, hd]

private lemma zi {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (f : E → Bool) :
    ∑ v : V, delta src dst f v = 0 := by
  rw [zd]
  simp

private lemma zh {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (f : E → Bool) (hne : ∃ v : V, delta src dst f v ≠ 0) :
    ∃ s : V, 0 < delta src dst f s := by
  by_contra h
  push Not at h
  have h0 : ∑ v : V, (-delta src dst f v) = 0 := by
    rw [Finset.sum_neg_distrib, zi, neg_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ => neg_nonneg.mpr (h v))] at h0
  obtain ⟨v, hv⟩ := hne
  exact hv (neg_eq_zero.mp (h0 v (Finset.mem_univ v)))

private def flipEdge {E : Type} [DecidableEq E] (f : E → Bool) (e : E) : E → Bool :=
  fun x => if x = e then !f x else f x

private def flipList {E : Type} [DecidableEq E] (f : E → Bool) (es : List E) : E → Bool :=
  fun x => if x ∈ es then !f x else f x

private def ResEdge {V E : Type} (src dst : E → V) (f : E → Bool) (e : E) (u w : V) : Prop :=
  (f e = false ∧ src e = u ∧ dst e = w) ∨ (f e = true ∧ dst e = u ∧ src e = w)

private lemma zm {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (f : E → Bool) (e : E) (u w : V)
    (he : ResEdge src dst f e u w) (v : V) :
    delta src dst (flipEdge f e) v =
      delta src dst f v + (if w = v then 1 else 0) - (if u = v then 1 else 0) := by
  have hdiff : delta src dst (flipEdge f e) v - delta src dst f v =
      (if w = v then 1 else 0) - (if u = v then 1 else 0) := by
    unfold delta
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e]
    · unfold ResEdge at he
      rcases he with ⟨hf, hsrc, hdst⟩ | ⟨hf, hdst, hsrc⟩
      · have hf' : flipEdge f e e = true := by simp [flipEdge, hf]
        simp only [flowVal, hf, hf', hsrc, hdst]
        by_cases hw : w = v <;> by_cases hu : u = v <;> simp [hw, hu]
      · have hf' : flipEdge f e e = false := by simp [flipEdge, hf]
        simp only [flowVal, hf, hf', hsrc, hdst]
        by_cases hw : w = v <;> by_cases hu : u = v <;> simp [hw, hu]
    · intro x _ hxe
      have hfx : flipEdge f e x = f x := by simp [flipEdge, hxe]
      simp [flowVal, hfx]
    · intro heu
      exact absurd (Finset.mem_univ e) heu
  omega

private inductive ResWalk {V E : Type} (src dst : E → V) (f : E → Bool) :
    V → V → List E → Prop
  | nil (u : V) : ResWalk src dst f u u []
  | cons {u m w : V} {e : E} {es : List E} :
      ResEdge src dst f e u m → ResWalk src dst f m w es → ResWalk src dst f u w (e :: es)

private lemma zc {V E : Type} {src dst : E → V} {f : E → Bool}
    {u m w : V} {L₁ L₂ : List E}
    (h₁ : ResWalk src dst f u m L₁) (h₂ : ResWalk src dst f m w L₂) :
    ResWalk src dst f u w (L₁ ++ L₂) :=
  match h₁ with
  | .nil _ => h₂
  | .cons step htail => .cons step (zc htail h₂)

private lemma zj {V E : Type} {src dst : E → V} {f : E → Bool}
    {e : E} {u₁ w₁ u₂ w₂ : V}
    (h₁ : ResEdge src dst f e u₁ w₁) (h₂ : ResEdge src dst f e u₂ w₂) :
    u₁ = u₂ ∧ w₁ = w₂ := by
  unfold ResEdge at h₁ h₂
  cases hf : f e <;> simp_all

private lemma zb {V E : Type} {src dst : E → V} {f : E → Bool}
    {a b : V} {L : List E} (h : ResWalk src dst f a b L)
    {e : E} (heL : e ∈ L) {s m : V} (he : ResEdge src dst f e s m) :
    ∃ L' : List E, L'.length < L.length ∧ (∀ x ∈ L', x ∈ L) ∧ ResWalk src dst f m b L' := by
  match h with
  | .nil _ => simp at heL
  | .cons (e := e₀) (es := es) hstep htail =>
      rw [List.mem_cons] at heL
      rcases heL with rfl | hees
      · obtain ⟨_, rfl⟩ := zj hstep he
        exact ⟨es, Nat.lt_succ_self _, fun _ hx => List.mem_cons_of_mem _ hx, htail⟩
      · obtain ⟨L', hlen, hsub, hwalk⟩ := zb htail hees he
        exact ⟨L', Nat.lt_trans hlen (Nat.lt_succ_self _),
          fun x hx => List.mem_cons_of_mem _ (hsub x hx), hwalk⟩

private lemma zn {V E : Type} {src dst : E → V} {f : E → Bool}
    {n : ℕ} {s t : V} {L : List E} (hlen : L.length ≤ n)
    (h : ResWalk src dst f s t L) :
    ∃ L' : List E, L'.Nodup ∧ (∀ x ∈ L', x ∈ L) ∧ ResWalk src dst f s t L' := by
  induction n generalizing s t L with
  | zero =>
      cases L with
      | nil => exact ⟨[], List.nodup_nil, fun _ hx => hx, h⟩
      | cons => simp at hlen
  | succ n ih =>
      match L, h with
      | [], h => exact ⟨[], List.nodup_nil, fun _ hx => hx, h⟩
      | e :: rest, .cons hstep htail =>
          by_cases he : e ∈ rest
          · obtain ⟨L₁, hlen₁, hsub₁, hwalk₁⟩ := zb htail he hstep
            have hle : (e :: L₁).length ≤ n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            obtain ⟨L', hnodup, hsub', hwalk'⟩ := ih hle (.cons hstep hwalk₁)
            refine ⟨L', hnodup, fun x hx => ?_, hwalk'⟩
            rcases List.mem_cons.mp (hsub' x hx) with rfl | hx₁
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub₁ x hx₁)
          · have hle : rest.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            obtain ⟨rest', hnodup, hsub', hwalk'⟩ := ih hle htail
            have he' : e ∉ rest' := fun hx => he (hsub' e hx)
            refine ⟨e :: rest', List.nodup_cons.mpr ⟨he', hnodup⟩, fun x hx => ?_,
              .cons hstep hwalk'⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub' x hx')

private lemma zo {E : Type} [DecidableEq E] (f : E → Bool) (e : E) (es : List E)
    (he : e ∉ es) :
    flipList f (e :: es) = flipEdge (flipList f es) e := by
  funext x
  unfold flipList flipEdge
  by_cases hxe : x = e
  · subst hxe
    simp [he]
  · simp [hxe]

private lemma za {V E : Type} [DecidableEq E]
    {src dst : E → V} {f : E → Bool} {e : E} {es : List E} {u w : V}
    (he : e ∉ es) (h : ResEdge src dst f e u w) :
    ResEdge src dst (flipList f es) e u w := by
  simpa [ResEdge, flipList, he] using h

private lemma ze {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (f : E → Bool) {s t : V} {es : List E}
    (hnodup : es.Nodup) (hwalk : ResWalk src dst f s t es) (v : V) :
    delta src dst (flipList f es) v =
      delta src dst f v + (if t = v then 1 else 0) - (if s = v then 1 else 0) := by
  induction hwalk with
  | nil u =>
      have : flipList f [] = f := by funext x; simp [flipList]
      rw [this]
      simp
  | @cons u m w e rest hstep htail ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨he, hnodup_rest⟩
      have hih := ih hnodup_rest
      rw [zo f e rest he]
      rw [zm src dst (flipList f rest) e u m
        (za he hstep) v]
      rw [hih]
      omega

private lemma zl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V)
    (hcut : ∀ U : Finset V,
      (Finset.univ.filter fun e => src e ∉ U ∧ dst e ∈ U).card ≤
        2 * (Finset.univ.filter fun e => src e ∈ U ∧ dst e ∉ U).card)
    (f : E → Bool) (hne : ∃ v : V, delta src dst f v ≠ 0) :
    ∃ s t : V, 0 < delta src dst f s ∧ delta src dst f t < 0 ∧
      ∃ L : List E, ResWalk src dst f s t L := by
  classical
  let A : Finset V :=
    Finset.univ.filter (fun w => ∃ s : V, 0 < delta src dst f s ∧ ∃ L : List E, ResWalk src dst f s w L)
  have hneg : ∃ t ∈ A, delta src dst f t < 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨s₀, hs₀⟩ := zh src dst f hne
    have hs₀A : s₀ ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s₀, hs₀, [], .nil s₀⟩
    have hsum_pos : 0 < ∑ w ∈ A, delta src dst f w :=
      Finset.sum_pos' (fun w hw => hno w hw) ⟨s₀, hs₀A, hs₀⟩
    have hin : ∀ e ∈ Finset.univ.filter (fun e => src e ∉ A ∧ dst e ∈ A), flowVal f e = 1 := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨hsrc, hdst⟩
      cases hf : f e
      · simp [flowVal, hf]
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hdst
        obtain ⟨s, hs, L, hL⟩ := hdst
        have hstep : ResEdge src dst f e (dst e) (src e) := Or.inr ⟨hf, rfl, rfl⟩
        have hsrcA : src e ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨s, hs, L ++ [e], zc hL (.cons hstep (.nil _))⟩
        exact absurd hsrcA hsrc
    have hout : ∀ e ∈ Finset.univ.filter (fun e => src e ∈ A ∧ dst e ∉ A), flowVal f e = 2 := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨hsrc, hdst⟩
      cases hf : f e
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hsrc
        obtain ⟨s, hs, L, hL⟩ := hsrc
        have hstep : ResEdge src dst f e (src e) (dst e) := Or.inl ⟨hf, rfl, rfl⟩
        have hdstA : dst e ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨s, hs, L ++ [e], zc hL (.cons hstep (.nil _))⟩
        exact absurd hdstA hdst
      · simp [flowVal, hf]
    have hsum_eq : ∑ w ∈ A, delta src dst f w =
        ((Finset.univ.filter fun e => src e ∉ A ∧ dst e ∈ A).card : ℤ) -
          2 * ((Finset.univ.filter fun e => src e ∈ A ∧ dst e ∉ A).card : ℤ) := by
      rw [zd, Finset.sum_congr rfl hin, Finset.sum_congr rfl hout]
      simp [mul_comm]
    have hc := hcut A
    omega
  obtain ⟨t, htA, ht⟩ := hneg
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at htA
  obtain ⟨s, hs, L, hL⟩ := htA
  exact ⟨s, t, hs, ht, L, hL⟩

private lemma zp {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V)
    (hcut : ∀ U : Finset V,
      (Finset.univ.filter fun e => src e ∉ U ∧ dst e ∈ U).card ≤
        2 * (Finset.univ.filter fun e => src e ∈ U ∧ dst e ∉ U).card)
    (f : E → Bool) (hne : ∃ v : V, delta src dst f v ≠ 0) :
    ∃ f' : E → Bool,
      ∑ v : V, (delta src dst f' v).natAbs < ∑ v : V, (delta src dst f v).natAbs := by
  obtain ⟨s, t, hs, ht, L, hL⟩ := zl src dst hcut f hne
  obtain ⟨es, hnodup, _, hes⟩ := zn (le_refl L.length) hL
  have hst : s ≠ t := by
    intro h
    subst h
    omega
  refine ⟨flipList f es, ?_⟩
  have hle : ∀ v ∈ (Finset.univ : Finset V),
      (delta src dst (flipList f es) v).natAbs ≤ (delta src dst f v).natAbs := by
    intro v _
    have hv := ze src dst f hnodup hes v
    by_cases hvs : v = s
    · subst hvs
      simp [hst.symm] at hv
      omega
    · by_cases hvt : v = t
      · subst hvt
        simp [Ne.symm hvs] at hv
        omega
      · simp [Ne.symm hvs, Ne.symm hvt] at hv
        omega
  have hlts : (delta src dst (flipList f es) s).natAbs < (delta src dst f s).natAbs := by
    have hv := ze src dst f hnodup hes s
    simp [hst.symm] at hv
    omega
  exact Finset.sum_lt_sum hle ⟨s, Finset.mem_univ s, hlts⟩

private lemma zf {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V)
    (hcut : ∀ U : Finset V,
      (Finset.univ.filter fun e => src e ∉ U ∧ dst e ∈ U).card ≤
        2 * (Finset.univ.filter fun e => src e ∈ U ∧ dst e ∉ U).card) :
    ∀ (n : ℕ) (f : E → Bool), (∑ v : V, (delta src dst f v).natAbs) = n →
      ∃ g : E → Bool, ∀ v : V, delta src dst g v = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro f hn
      by_cases hbal : ∀ v : V, delta src dst f v = 0
      · exact ⟨f, hbal⟩
      · have hne : ∃ v : V, delta src dst f v ≠ 0 := by
          push Not at hbal
          exact hbal
        obtain ⟨f', hlt⟩ := zp src dst hcut f hne
        exact ih _ (hn ▸ hlt) f' rfl

theorem exists_balanced {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V)
    (hcut : ∀ U : Finset V,
      (Finset.univ.filter fun e => src e ∉ U ∧ dst e ∈ U).card ≤
        2 * (Finset.univ.filter fun e => src e ∈ U ∧ dst e ∉ U).card) :
    ∃ g : E → ℤ, (∀ e, 1 ≤ g e ∧ g e ≤ 2) ∧
      ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => dst e = v), g e) =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), g e := by
  let : DecidableEq E := Classical.decEq E
  obtain ⟨f, hcons⟩ := zf src dst hcut _ (fun _ => false) rfl
  refine ⟨flowVal f, zk f, fun v => ?_⟩
  exact (zg src dst f v).mp (hcons v)

end OMA.P_opg_3_flow_R2_H2_R2_H2

theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R2_H2_R2.H2 :=
  fun _ _ _ _ _ src dst hcut => OMA.P_opg_3_flow_R2_H2_R2_H2.exists_balanced src dst hcut
