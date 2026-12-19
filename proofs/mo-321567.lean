import OMAStatements.S_mo_321567

namespace OMA.S_mo_321567
open Finset
noncomputable section

private theorem affSum {F : Type*} [Field F] [Fintype F] (f : F → ℝ) (b m : F) (hm : m ≠ 0) :
    ∑ t, f (b+m*t) = ∑ t, f t := by
  let e : F ≃ F :=
    { toFun := fun t => b+m*t
      invFun := fun y => (y-b)/m
      left_inv := fun t => by field_simp; ring
      right_inv := fun t => by field_simp; ring }
  exact e.sum_comp f

private theorem lineAll {p : ℕ} [Fact p.Prime] (w : Pt p → ℝ) (s : Dir p) :
    ∑ a, lineMean w s a = (p:ℝ)*mean w := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have grid : ∑ a, ∑ t, w (point s a t) = ∑ x, w x := by
    rw [Fintype.sum_prod_type]
    cases s with
    | none => rfl
    | some m =>
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      simpa [point,add_comm] using affSum (fun y => w (t,y)) (m*t) (1 : ZMod p) one_ne_zero
  simp only [lineMean,←Finset.sum_div,grid,mean]
  field_simp

private theorem reconstruct {p : ℕ} [Fact p.Prime] (w : Pt p → ℝ) (x : Pt p) :
    ∑ s, lineMean w s (label s x) = w x+(p:ℝ)*mean w := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let row (t : ZMod p) := ∑ y, w (t,y)
  have hsum (t : ZMod p) : (∑ m, w (t,(x.2-m*x.1)+m*t)) =
      row t + if t=x.1 then p*w x - row t else 0 := by
    by_cases he : t=x.1
    · subst t
      simp [ZMod.card,sub_add_cancel,row]
    · have h := affSum (fun y => w (t,y)) x.2 (t-x.1) (sub_ne_zero.mpr he)
      simp only [if_neg he,add_zero]
      convert h using 2
      ring_nf
  rw [Fintype.sum_option]
  simp only [lineMean,point,label,Option.elim_none,Option.elim_some,← Finset.sum_div]
  rw [Finset.sum_comm (s := (univ : Finset (ZMod p))) (t := (univ : Finset (ZMod p)))]
  simp_rw [hsum]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change row x.1 / p + ((∑ t, row t) + ((p:ℝ)*w x - row x.1))/p = w x + p*((∑ x, w x)/(p:ℝ)^2)
  rw [Fintype.sum_prod_type]
  change _ = w x + p*((∑ t, row t)/(p:ℝ)^2)
  field_simp
  ring

private theorem ridge {p : ℕ} [Fact p.Prime] (s j : Dir p) (a : ZMod p) (f : ZMod p → ℝ)
    (hf : ∑ b, f b = 0) :
    ∑ t, f (label s (point j a t)) = if s=j then p*f a else 0 := by
  cases s with
  | none =>
    cases j with
    | none => simp [point,label,ZMod.card]
    | some m => simpa [point,label] using hf
  | some m =>
    cases j with
    | none =>
      simpa [point,label,sub_eq_add_neg,add_comm] using
        (affSum f (-(m*a)) (1 : ZMod p) one_ne_zero).trans hf
    | some l =>
      by_cases h : m=l
      · subst l
        simp [point,label,ZMod.card]
      · have hg := (affSum f a (l-m) (sub_ne_zero.mpr (Ne.symm h))).trans hf
        simpa [point,label,h,sub_eq_add_neg,add_mul,neg_mul,add_assoc,add_comm,add_left_comm] using hg

private theorem lineAssembly {p : ℕ} [Fact p.Prime] (c : ℝ) (g : Dir p → ZMod p → ℝ)
    (hg : centered g) (j : Dir p) (a : ZMod p) : lineMean (assemble c g) j a = c+g j a := by
  classical
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [lineMean,assemble,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  rw [Finset.sum_comm (s := (univ : Finset (ZMod p))) (t := (univ : Finset (Dir p)))]
  simp_rw [fun s => ridge s j a (g s) (hg s)]
  simp
  field_simp

private theorem meanAssembly {p : ℕ} [Fact p.Prime] (c : ℝ) (g : Dir p → ZMod p → ℝ)
    (hg : centered g) : mean (assemble c g) = c := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ht := lineAll (assemble c g) none
  simp [lineAssembly c g hg,Finset.sum_add_distrib,hg none,ZMod.card] at ht
  exact (ht.resolve_right (Fact.out : p.Prime).ne_zero).symm

end
end OMA.S_mo_321567

namespace OMA.S_mo_321567
open Finset
noncomputable section

private theorem classify {p : ℕ} [Fact p.Prime] (w : Pt p → ℝ) :
      (∃! cg : ℝ × (Dir p → ZMod p → ℝ), centered cg.2 ∧ w = assemble cg.1 cg.2) ∧
      (∀ c g, centered g → w = assemble c g →
        c = mean w ∧ (∀ s a, g s a = lineMean w s a - mean w) ∧
        (∀ k : ℕ, w ∈ admissible k ↔
          (∀ x, 0 ≤ assemble c g x) ∧ (active g).card + k ≤ p+1)) := by
  classical
  let g₀ (s : Dir p) (a : ZMod p) := lineMean w s a - mean w
  have h₀ : centered g₀ := by
    intro s
    simp [g₀,Finset.sum_sub_distrib,lineAll,ZMod.card]
  have hw : w = assemble (mean w) g₀ := by
    funext x
    simp only [assemble,g₀,Finset.sum_sub_distrib,reconstruct,Finset.sum_const,
      Finset.card_univ,Fintype.card_option,ZMod.card,nsmul_eq_mul]
    change _ = _ + (_ - (↑(p+1:ℕ):ℝ)*_)
    push_cast
    ring
  have recover (c : ℝ) (g : Dir p → ZMod p → ℝ) (hg : centered g) (he : w = assemble c g) :
      c = mean w ∧ g = g₀ := by
    have hc : mean w = c := he ▸ meanAssembly c g hg
    refine ⟨hc.symm,?_⟩
    funext s a
    simp [g₀,he,lineAssembly c g hg,meanAssembly c g hg]
  refine ⟨⟨⟨mean w,g₀⟩,⟨h₀,hw⟩,?_⟩,?_⟩
  · rintro ⟨c,g⟩ ⟨hg,he⟩
    exact Prod.ext (recover c g hg he).1 (recover c g hg he).2
  · intro c g hg he
    obtain ⟨hc,hg'⟩ := recover c g hg he
    refine ⟨hc,fun s a => congrFun (congrFun hg' s) a,?_⟩
    have hd : evens w = (active g)ᶜ := by
      ext s
      simp only [evens,active,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,not_not]
      constructor
      · intro hs
        funext a
        have h := congrFun (congrFun hg' s) a
        simpa [g₀,hs a] using h
      · intro hs a
        have h := congrFun (congrFun hg' s) a
        have hzero : g s a = 0 := congrFun hs a
        change g s a = lineMean w s a - mean w at h
        linarith
    intro k
    change ((∀ x, 0 ≤ w x) ∧ k ≤ (evens w).card) ↔ _
    rw [he,← he,hd,Finset.card_compl]
    have hcard : Fintype.card (Dir p) = p+1 := by simp [Dir,ZMod.card]
    have hle := Finset.card_le_univ (active g)
    rw [hcard] at hle ⊢
    rw [he]
    apply and_congr_right
    intro _
    omega
end
end OMA.S_mo_321567

namespace OMA.S_mo_321567
open Finset
noncomputable section

private theorem nonconv {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 3 ≤ k) (hp : k ≤ p) :
    ¬Convex ℝ (@admissible p _ k) := by
  classical
  intro h
  let f (a : ZMod p) : ℝ := (if a=0 then 1 else 0) - (if a=1 then 1 else 0)
  have hf : (∑ a, f a)=0 := by simp [f,Finset.sum_sub_distrib]
  have hf0 : f 0=1 := by simp [f]
  have hn : f ≠ 0 := by
    intro he
    have := congrFun he 0
    simp [hf0] at this
  let G (s j : Dir p) : ZMod p → ℝ := if j=s then f else 0
  let z (s : Dir p) := assemble 1 (G s)
  have hc (s : Dir p) : centered (G s) := by
    intro j
    by_cases hj : j=s <;> simp [G,hj,hf]
  have hz (s : Dir p) (x : Pt p) : z s x = 1+f (label s x) := by
    simp [z,assemble,G,ite_apply]
  have hmem (s : Dir p) : z s ∈ admissible k := by
    apply (((classify (z s)).2 1 (G s) (hc s) rfl).2.2 k).2
    constructor
    · intro x
      change 0 ≤ z s x
      rw [hz]
      dsimp [f]
      split_ifs <;> norm_num
    · have ha : active (G s) = {s} := by
        ext j
        by_cases hj : j=s <;> simp [active,G,hj,hn]
      rw [ha,Finset.card_singleton]
      omega
  let N := Fintype.card (Dir p)
  have hN : N = p+1 := by simp [N,ZMod.card]
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let q : ℝ := (N:ℝ)⁻¹
  have hq : 0 < q := inv_pos.mpr hpos
  have hqsum : (∑ _s : Dir p, q)=1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  have hh := h.sum_mem (t := (univ : Finset (Dir p))) (w := fun _ => q) (z := z)
    (fun _ _ => hq.le) hqsum (fun s _ => hmem s)
  let g (_s : Dir p) (a : ZMod p) := q*f a
  have hg : centered g := by intro s; simp [g,←Finset.mul_sum,hf]
  have hav : (∑ s, q • z s) = assemble 1 g := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hz,mul_add,mul_one,
      Finset.sum_add_distrib,hqsum,assemble,g]
  have hh' := ((((classify _).2 1 g hg hav).2.2 k).1 hh).2
  have ha : active g = univ := by
    ext s
    simp only [active,mem_filter,mem_univ,true_and,iff_true]
    intro he
    have hv := congrFun he 0
    change q*f 0=0 at hv
    rw [hf0,mul_one] at hv
    exact hq.ne' hv
  rw [ha,Finset.card_univ] at hh'
  change N+k ≤ p+1 at hh'
  rw [hN] at hh'
  omega
end
end OMA.S_mo_321567

namespace OMA.S_mo_321567
open Finset
private def pick (b : Fin 5 → Bool) (i : Fin 5) := if b i then permA i else permB i

private theorem concrete :
    ((∀ i : Fin 5, (univ.filter (fun j => support5 i j)).card=2) ∧
     (∀ j : Fin 5, (univ.filter (fun i => support5 i j)).card=2) ∧
     (∀ a : Fin 5, (univ.filter (fun i => support5 i (a+i))).card=2) ∧
     ¬∃ f : Fin 5 → Fin 5, Function.Injective f ∧ Function.Injective (fun i => f i-i) ∧
        ∀ i, support5 i (f i)) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rintro ⟨f,hf,hg,hS⟩
  let b (i : Fin 5) := decide (f i=permA i)
  have h : pick b = f := by
    funext i
    have hs : f i=permA i ∨ f i=permB i := of_decide_eq_true (hS i)
    by_cases ha : f i=permA i
    · simp [pick,b,ha]
    · simpa [pick,b,ha] using (hs.resolve_left ha).symm
  have hn : ¬∃ b : Fin 5 → Bool, Function.Injective (pick b) ∧
      Function.Injective (fun i => pick b i-i) := by decide
  exact hn ⟨b,h ▸ hf,h ▸ hg⟩
end OMA.S_mo_321567

open OMA.S_mo_321567 in
theorem OMA.solution : type_of% @OMA.S_mo_321567.main :=
  ⟨fun _ _ w => classify w, fun _ _ k => nonconv k, concrete⟩
