import OMAReductions.R_mo_362233_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib
namespace MO362233Top
open OMA.S_mo_362233
variable {X: Type}
noncomputable def pl {m n: ℕ} (s: Simplex X n) (f: Fin (m+1) → Fin (n+1)): Simplex X m:=
  s ∘ stdSimplex.map f
lemma pl_pl {l m n: ℕ} (s: Simplex X n) (f: Fin (m+1) → Fin (n+1))
    (e: Fin (l+1) → Fin (m+1)): pl (pl s f) e = pl s (f ∘ e):=by
  funext x
  simp only [pl,Function.comp_apply]
  rw [← stdSimplex.map_comp_apply]
def fr (p q: ℕ) (i: Fin (p+1)): Fin (p + q+1):=⟨i,by omega⟩
def bk (p q: ℕ) (i: Fin (q+1)): Fin (p + q+1):=⟨p + i,by omega⟩
noncomputable def cup {p q: ℕ} (u: Cochain X p) (v: Cochain X q): Cochain X (p + q):=
  fun s => u (pl s (fr p q)) * v (pl s (bk p q))
lemma sum_split (p q: ℕ) (F: ℕ → ℝ):
    ∑ i: Fin (p + q+1 + 1),F i = ∑ i: Fin (p+1),F i + ∑ j: Fin (q+1),F (p+1 + j):=by
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun j => F (p+1 + j)),← Finset.sum_range_add]
  congr 2; omega
theorem delta_cup {p q: ℕ} (u: Cochain X p) (v: Cochain X q) (s: Simplex X (p + q+1)):
    delta (cup u v) s =
      delta u (pl s fun i: Fin (p+1 + 1) => ⟨i,by omega⟩) *
          v (pl s fun i: Fin (q+1) => ⟨p+1 + i,by omega⟩) +
        (-1) ^ p * (u (pl s fun i: Fin (p+1) => ⟨i,by omega⟩) *
          delta v (pl s fun i: Fin (q+1 + 1) => ⟨p + i,by omega⟩)):=by
  have key: ∀ i: Fin (p + q+1 + 1),(-1: ℝ) ^ i.val * cup u v (s ∘ stdSimplex.map i.succAbove)
      = if i.val < p+1 then (-1) ^ i.val *
          (u (pl s fun j: Fin (p+1) => i.succAbove (fr p q j)) *
            v (pl s fun j: Fin (q+1) => ⟨p+1 + j,by omega⟩))
        else (-1) ^ i.val * (u (pl s fun j: Fin (p+1) => ⟨j,by omega⟩) *
            v (pl s fun j: Fin (q+1) => i.succAbove (bk p q j))):=by
    intro i
    change _ * (u (pl (pl s i.succAbove) _) * v (pl (pl s i.succAbove) _)) = _
    rw [pl_pl,pl_pl]
    split_ifs with h
    · congr 4
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove,bk,Fin.lt_def,Fin.val_castSucc]
      split_ifs with h1
      · omega
      · simp only [Fin.val_succ]; omega
    · congr 4
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove,fr,Fin.lt_def,Fin.val_castSucc]
      split_ifs with h1
      · rfl
      · omega
  let T: ℕ → ℝ:=fun i => if h: i < p + q+1 + 1 then
    (-1: ℝ) ^ i * cup u v (s ∘ stdSimplex.map (Fin.succAbove ⟨i,h⟩)) else 0
  have e1: delta (cup u v) s = ∑ i: Fin (p + q+1 + 1),T i:=by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T,dif_pos i.2]
  have e2: delta u (pl s fun i: Fin (p+1 + 1) => ⟨i,by omega⟩) = ∑ i: Fin (p+1),
      (-1: ℝ) ^ i.val * u (pl s fun j: Fin (p+1) =>
        Fin.succAbove (⟨i,by omega⟩: Fin (p + q+1 + 1)) (fr p q j)) +
      (-1) ^ (p+1) * u (pl s fun j: Fin (p+1) => ⟨j,by omega⟩):=by
    rw [delta,Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ * u (pl (pl s _) _) = _
      rw [pl_pl]
      refine congrArg (fun f => _ * u (pl s f)) (funext fun j => Fin.ext ?_)
      simp only [Function.comp_apply,Fin.succAbove,fr,Fin.lt_def,Fin.val_castSucc]
      split_ifs <;> simp
    · change _ * u (pl (pl s _) _) = _
      rw [pl_pl]
      refine congrArg (fun f => _ * u (pl s f)) (funext fun j => Fin.ext ?_)
      simp
  have e3: delta v (pl s fun i: Fin (q+1 + 1) => ⟨p + i,by omega⟩) =
      v (pl s fun j: Fin (q+1) => ⟨p+1 + j,by omega⟩) + ∑ i: Fin (q+1),
      (-1: ℝ) ^ (i.val+1) * v (pl s fun j: Fin (q+1) =>
        Fin.succAbove (⟨p+1 + i,by omega⟩: Fin (p + q+1 + 1)) (bk p q j)):=by
    rw [delta,Fin.sum_univ_succ]
    congr 1
    · change _ * v (pl (pl s _) _) = _
      rw [pl_pl]
      simp only [Fin.val_zero,pow_zero,one_mul]
      congr 2
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove_zero,Fin.val_succ]
      omega
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ * v (pl (pl s _) _) = _
      rw [pl_pl]
      congr 3
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove,bk,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> simp <;> omega
  rw [e1,sum_split,e2,e3,add_mul,mul_add,mul_add,Finset.sum_mul,Finset.mul_sum,
    Finset.mul_sum]
  have h1: ∑ i: Fin (p+1),T i = ∑ i: Fin (p+1),(-1: ℝ) ^ i.val *
      u (pl s fun j: Fin (p+1) =>
        Fin.succAbove (⟨i,by omega⟩: Fin (p + q+1 + 1)) (fr p q j)) *
      v (pl s fun j: Fin (q+1) => ⟨p+1 + j,by omega⟩):=by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi: i.val < p + q+1 + 1:=by omega
    simp only [T,dif_pos hi]
    rw [key ⟨i,hi⟩,if_pos i.2,mul_assoc]
  have h2: ∑ i: Fin (q+1),T (p+1 + i) = ∑ i: Fin (q+1),(-1: ℝ) ^ p *
      (u (pl s fun j: Fin (p+1) => ⟨j,by omega⟩) * ((-1: ℝ) ^ (i.val+1) *
        v (pl s fun j: Fin (q+1) =>
          Fin.succAbove (⟨p+1 + i,by omega⟩: Fin (p + q+1 + 1)) (bk p q j)))):=by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi: p+1 + i.val < p + q+1 + 1:=by omega
    simp only [T,dif_pos hi]
    rw [key ⟨p+1 + i,hi⟩,if_neg (by simp only; omega)]
    ring
  rw [h1,h2]
  ring
section CupOne
noncomputable def ps {m n: ℕ} (s: Simplex X n) (f: ℕ → ℕ): Simplex X m:=
  pl s fun i => ⟨min (f i) n,by omega⟩
def skip (j i: ℕ): ℕ:=if i < j then i else i+1
lemma ps_congr {m n: ℕ} (s: Simplex X n) {f f': ℕ → ℕ} (h: ∀ t ≤ m,f t = f' t):
    (ps s f: Simplex X m) = ps s f':=by
  refine congrArg (pl s) (funext fun i => Fin.ext ?_)
  simp only [h i (by omega)]
lemma succAbove_val {n: ℕ} (j: Fin (n+1)) (i: Fin n): (j.succAbove i).val = skip j i:=by
  simp only [Fin.succAbove,skip,Fin.lt_def,Fin.val_castSucc]
  split_ifs <;> simp
lemma ps_face {m n: ℕ} (s: Simplex X (n+1)) (j: Fin (n+1 + 1)) {f: ℕ → ℕ}
    (hf: ∀ t ≤ m,f t ≤ n):
    (ps (s ∘ stdSimplex.map j.succAbove) f: Simplex X m) = ps s fun t => skip j (f t):=by
  change pl (pl s _) _ = pl s _
  rw [pl_pl]
  refine congrArg (pl s) (funext fun i => Fin.ext ?_)
  have h:=hf i (by omega)
  simp only [Function.comp_apply,succAbove_val,min_eq_left h]
  rw [min_eq_left]
  unfold skip; split_ifs <;> omega
lemma delta_ps {p n: ℕ} (u: Cochain X p) (s: Simplex X n) (f: ℕ → ℕ):
    delta u (ps s f) = ∑ t ∈ Finset.range (p+1 + 1),
      (-1: ℝ) ^ t * u (ps s fun i => f (skip t i)):=by
  rw [← Fin.sum_univ_eq_sum_range (fun t => (-1: ℝ) ^ t * u (ps s fun i => f (skip t i)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ * u (pl (pl s _) _) = _
  rw [pl_pl]
  refine congrArg (fun g => _ * u (pl s g)) (funext fun i => Fin.ext ?_)
  simp only [Function.comp_apply,succAbove_val]
lemma continuous_ps [TopologicalSpace X] {m n: ℕ} {s: Simplex X n} (hs: Continuous s)
    (f: ℕ → ℕ): Continuous (ps s f: Simplex X m):=
  hs.comp (stdSimplex.continuous_map _)
noncomputable def cup1 {p q: ℕ} (n: ℕ) (u: Cochain X p) (v: Cochain X q): Cochain X n:=
  fun s => ∑ i ∈ Finset.range p,(-1: ℝ) ^ i *
    (u (ps s fun t => if t ≤ i then t else t + q - 1) * v (ps s fun t => i + t))
theorem delta_cup1 {p q n: ℕ} (hn: n+1 = p + q) (hq: Even q)
    (hq0: 0 < q) {u: Cochain X p} {v: Cochain X q}
    {s: Simplex X (n+1)} (hu: ∀ f,delta u (ps s f) = 0) (hv: ∀ f,delta v (ps s f) = 0):
    delta (cup1 n u v) s = v (ps s fun t => t) * u (ps s fun t => q + t) -
      u (ps s fun t => t) * v (ps s fun t => p + t):=by
  let V: ℕ → ℝ:=fun i => v (ps s fun t => i + t)
  let W: ℕ → ℝ:=fun i => u (ps s fun t => if t ≤ i then t else t + q)
  let W': ℕ → ℝ:=fun i => u (ps s fun t => if t < i then t else t + q)
  let α: ℕ → ℕ → ℕ:=fun i t => if t ≤ i then t else t + q - 1
  let A: ℕ → ℕ → ℝ:=fun i t => u (ps s fun x => α i (skip t x))
  let Pi: ℕ → ℝ:=fun i => ∑ t ∈ Finset.range i,(-1: ℝ) ^ t * A i t
  let Qi: ℕ → ℝ:=fun i => ∑ t ∈ Finset.range (p - i),(-1: ℝ) ^ (i+1 + 1 + t) * A i (i+1 + 1 + t)
  have hAi: ∀ i,A i i = W' i:=fun i => by
    refine congrArg u (ps_congr s fun x _ => ?_)
    simp only [α,skip]; split_ifs <;> omega
  have hAi1: ∀ i,A i (i+1) = W i:=fun i => by
    refine congrArg u (ps_congr s fun x _ => ?_)
    simp only [α,skip]; split_ifs <;> omega
  have hW: ∀ i,W' (i+1) = W i:=fun i => by
    refine congrArg u (ps_congr s fun x _ => ?_)
    split_ifs <;> omega
  have hcu: ∀ i,i ≤ p → Pi i + (-1) ^ i * W' i + (-1) ^ (i+1) * W i + Qi i = 0:=by
    intro i hi
    have h1:=hu (α i)
    rw [delta_ps,show p+1 + 1 = i+1 + 1 + (p - i) by omega,Finset.sum_range_add,
      Finset.sum_range_succ,Finset.sum_range_succ] at h1
    rw [← hAi,← hAi1]
    exact h1
  have hcv: ∀ i,∑ t ∈ Finset.range q,(-1: ℝ) ^ (t+1) * v (ps s fun x => i + skip (t+1) x)
      = V i - V (i+1):=by
    intro i
    have h1:=hv (fun t => i + t)
    rw [delta_ps,Finset.sum_range_succ,Finset.sum_range_succ'] at h1
    have h2: v (ps s fun x => i + skip 0 x) = V (i+1):=by
      refine congrArg v (ps_congr s fun x _ => ?_)
      simp only [skip]; split_ifs <;> omega
    have h3: v (ps s fun x => i + skip (q+1) x) = V i:=by
      refine congrArg v (ps_congr s fun x hx => ?_)
      simp only [skip]; split_ifs <;> omega
    rw [h2,h3,pow_succ,hq.neg_one_pow] at h1
    linarith
  have hS: ∀ i,i < p → ∑ j ∈ Finset.range (n+1 + 1),(-1: ℝ) ^ j *
      (u (ps s fun t => skip j (α i t)) * v (ps s fun t => skip j (i + t))) =
      Pi (i+1) * V (i+1) + W i * ((-1) ^ i * (V i - V (i+1))) - Qi i * V i:=by
    intro i hi
    rw [show n+1 + 1 = i+1 + q + (p - i) by omega,Finset.sum_range_add,Finset.sum_range_add,
      ← hcv,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h1: u (ps s fun t => skip j (α i t)) = A (i+1) j:=by
          refine congrArg u (ps_congr s fun x _ => ?_)
          simp only [α,skip]; split_ifs <;> omega
        have h2: v (ps s fun t => skip j (i + t)) = V (i+1):=by
          refine congrArg v (ps_congr s fun x _ => ?_)
          simp only [skip]; split_ifs <;> omega
        rw [h1,h2]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h1: u (ps s fun t => skip (i+1 + j) (α i t)) = W i:=by
          refine congrArg u (ps_congr s fun x _ => ?_)
          simp only [α,skip]; split_ifs <;> omega
        have h2: v (ps s fun t => skip (i+1 + j) (i + t)) =
            v (ps s fun x => i + skip (j+1) x):=by
          refine congrArg v (ps_congr s fun x _ => ?_)
          simp only [skip]; split_ifs <;> omega
        rw [h1,h2]; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1: u (ps s fun t => skip (i+1 + q + j) (α i t)) = A i (i+1 + 1 + j):=by
        refine congrArg u (ps_congr s fun x _ => ?_)
        simp only [α,skip]; split_ifs <;> omega
      have h2: v (ps s fun t => skip (i+1 + q + j) (i + t)) = V i:=by
        refine congrArg v (ps_congr s fun x hx => ?_)
        simp only [skip]; split_ifs <;> omega
      have h3: (-1: ℝ) ^ (i+1 + q + j) = -(-1) ^ (i+1 + 1 + j):=by
        rw [show i+1 + q + j = i+1 + j + q by ring,pow_add _ _ q,hq.neg_one_pow]; ring
      rw [h1,h2,h3]; ring
  have hD: delta (cup1 n u v) s = ∑ i ∈ Finset.range p,(-1: ℝ) ^ i *
      (Pi (i+1) * V (i+1) + W i * ((-1) ^ i * (V i - V (i+1))) - Qi i * V i):=by
    have h1: delta (cup1 n u v) s = ∑ j ∈ Finset.range (n+1 + 1),∑ i ∈ Finset.range p,
        (-1: ℝ) ^ i * ((-1: ℝ) ^ j *
          (u (ps s fun t => skip j (α i t)) * v (ps s fun t => skip j (i + t)))):=by
      rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range p,(-1: ℝ) ^ i * ((-1: ℝ) ^ j *
          (u (ps s fun t => skip j (α i t)) * v (ps s fun t => skip j (i + t)))))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cup1,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ps_face s j (f:=fun t => if t ≤ i then t else t + q - 1)
        (fun t ht => by split_ifs <;> omega),ps_face s j (f:=fun t => i + t) (fun t ht => by omega)]
      ring
    rw [h1,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum,hS i (Finset.mem_range.mp hi)]
  let G: ℕ → ℝ:=fun i => W' i * V i + (-1) ^ i * Pi i * V i
  have hG: ∀ m,m ≤ p → ∑ i ∈ Finset.range m,(-1: ℝ) ^ i *
      (Pi (i+1) * V (i+1) + W i * ((-1) ^ i * (V i - V (i+1))) - Qi i * V i) = G 0 - G m:=by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ,ih (by omega)]
      have h1:=hcu m (by omega)
      have h2: ((-1: ℝ) ^ m) * (-1) ^ m = 1:=by rw [← mul_pow]; simp
      simp only [G,hW]
      rw [pow_succ] at h1 ⊢
      linear_combination (-(-1: ℝ) ^ m * V m) * h1 + (W m * (V m - V (m+1)) + W' m * V m - W m * V m) * h2
  rw [hD,hG p le_rfl]
  have h1:=hcu p le_rfl
  have h2: Qi p = 0:=by simp [Qi]
  have h3: ((-1: ℝ) ^ p) * (-1) ^ p = 1:=by rw [← mul_pow]; simp
  have h4: W p = u (ps s fun t => t):=congrArg u (ps_congr s fun x hx => by rw [if_pos hx])
  have h5: W' 0 = u (ps s fun t => q + t):=congrArg u (ps_congr s fun x hx => by simp; ring)
  have h6: V 0 = v (ps s fun t => t):=congrArg v (ps_congr s fun x hx => by simp)
  have h7: G p = W p * V p:=by
    simp only [G]
    rw [h2,pow_succ] at h1
    linear_combination ((-1: ℝ) ^ p * V p) * h1 + (-W' p * V p + W p * V p) * h3
  rw [h7,h4]
  simp only [G]
  rw [h5,h6]
  simp only [Pi,Finset.range_zero,Finset.sum_empty]
  ring
end CupOne
end MO362233Top
namespace MO362233Small
open OMA.S_mo_362233
abbrev D (n: ℕ):=stdSimplex ℝ (Fin n)
abbrev Ch (n p: ℕ):=(Fin p → D n) →₀ ℝ
variable {n p m: ℕ}
noncomputable def aff (v: Fin p → D n) (w: D p): D n:=
  ⟨∑ i,w.1 i • (v i).1,(convex_stdSimplex ℝ (Fin n)).sum_mem (fun i _ => w.2.1 i) w.2.2
    fun i _ => (v i).2⟩
lemma aff_aff (w: Fin p → D n) (v: Fin m → D p) (x: D m):
    aff (fun i => aff w (v i)) x = aff w (aff v x):=by
  apply Subtype.ext
  simp only [aff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,Finset.sum_smul,
    smul_smul]
  exact Finset.sum_comm
lemma continuous_aff (v: Fin p → D n): Continuous (aff v):=by
  refine Continuous.subtype_mk (continuous_finsetSum _ fun i _ => ?_) _
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
noncomputable def ctr (p: ℕ): D (p+1):=
  ⟨fun _ => 1 / (p+1),fun _ => by positivity,by simp; field_simp⟩
noncomputable def vtx (i: Fin p): D p:=⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩
lemma aff_vtx (v: Fin p → D n) (i: Fin p): aff v (vtx i) = v i:=by
  apply Subtype.ext
  simp [aff,vtx,Pi.single_apply]
lemma aff_id (x: D p): aff vtx x = x:=by
  apply Subtype.ext
  funext j
  simp [aff,vtx,Pi.single_apply]
noncomputable def bd: Ch n (p+1) →ₗ[ℝ] Ch n p:=
  Finsupp.linearCombination ℝ fun v => ∑ i: Fin (p+1),
    (-1: ℝ) ^ (i: ℕ) • Finsupp.single (v ∘ i.succAbove) 1
noncomputable def cone (b: D n): Ch n p →ₗ[ℝ] Ch n (p+1):=
  Finsupp.linearCombination ℝ fun v => Finsupp.single (Fin.cons b v: Fin (p+1) → D n) 1
lemma ch_ext {M: Type*} [AddCommMonoid M] [Module ℝ M] {f g: Ch n p →ₗ[ℝ] M}
    (h: ∀ v,f (Finsupp.single v 1) = g (Finsupp.single v 1)) (c: Ch n p): f c = g c:=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v)) c
lemma bd_single (v: Fin (p+1) → D n): bd (Finsupp.single v 1) = ∑ i: Fin (p+1),
    (-1: ℝ) ^ (i: ℕ) • Finsupp.single (v ∘ i.succAbove) 1:=by simp [bd]
lemma cone_single (b: D n) (v: Fin p → D n):
    cone b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v: Fin (p+1) → D n) 1:=by
  simp [cone]
lemma bd_cone0 (b: D n) (c: Ch n 0): bd (cone b c) = c:=by
  refine ch_ext (f:=bd ∘ₗ cone b) (g:=LinearMap.id) (fun v => ?_) c
  simp only [LinearMap.comp_apply,cone_single,bd_single,LinearMap.id_apply]
  simp
lemma bd_cone (b: D n) (c: Ch n (p+1)): bd (cone b c) = c - cone b (bd c):=by
  refine ch_ext (f:=bd ∘ₗ cone b) (g:=LinearMap.id - cone b ∘ₗ bd) (fun v => ?_) c
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,cone_single,bd_single,LinearMap.id_apply,
    map_sum,map_smul]
  rw [Fin.sum_univ_succ,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero,pow_zero,one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have: (Fin.cons b v: Fin (p+1 + 1) → D n) ∘ i.succ.succAbove =
        Fin.cons b (v ∘ i.succAbove):=by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [this,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
lemma bd_bd: ∀ {p: ℕ} (c: Ch n (p+1 + 1)),bd (bd c) = 0:=by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f:=bd ∘ₗ bd) (g:=0) fun v => ?_
    have: Finsupp.single v (1: ℝ) = cone (v 0) (Finsupp.single (Fin.tail v) 1):=by
      rw [cone_single,Fin.cons_self_tail]
    rw [LinearMap.comp_apply,this,bd_cone,map_sub,bd_cone0,sub_self,LinearMap.zero_apply]
  | succ p ih =>
    refine ch_ext (f:=bd ∘ₗ bd) (g:=0) fun v => ?_
    have: Finsupp.single v (1: ℝ) = cone (v 0) (Finsupp.single (Fin.tail v) 1):=by
      rw [cone_single,Fin.cons_self_tail]
    rw [LinearMap.comp_apply,this,bd_cone,map_sub,bd_cone,ih,map_zero,sub_zero,sub_self,
      LinearMap.zero_apply]
noncomputable def bar (v: Fin (p+1) → D n): D n:=aff v (ctr p)
noncomputable def sd: ∀ p,Ch n p →ₗ[ℝ] Ch n p
  | 0 => LinearMap.id
  | p+1 => Finsupp.linearCombination ℝ fun v => cone (bar v) (sd p (bd (Finsupp.single v 1)))
noncomputable def T: ∀ p,Ch n p →ₗ[ℝ] Ch n (p+1)
  | 0 => 0
  | p+1 => Finsupp.linearCombination ℝ fun v => cone (bar v)
      (Finsupp.single v 1 - sd (p+1) (Finsupp.single v 1) - T p (bd (Finsupp.single v 1)))
lemma sd_single (v: Fin (p+1) → D n): sd (p+1) (Finsupp.single v 1) =
    cone (bar v) (sd p (bd (Finsupp.single v 1))):=by simp [sd]
lemma T_single (v: Fin (p+1) → D n): T (p+1) (Finsupp.single v 1) = cone (bar v)
      (Finsupp.single v 1 - sd (p+1) (Finsupp.single v 1) - T p (bd (Finsupp.single v 1))):=by
  simp [T]
lemma bd_sd: ∀ {p: ℕ} (c: Ch n (p+1)),bd (sd (p+1) c) = sd p (bd c):=by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f:=bd ∘ₗ sd _) (g:=sd _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,sd_single,bd_cone0]; rfl
  | succ p ih =>
    refine ch_ext (f:=bd ∘ₗ sd _) (g:=sd _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,sd_single,bd_cone,ih,bd_bd,map_zero,map_zero,sub_zero]; rfl
lemma bd_T: ∀ {p: ℕ} (c: Ch n (p+1)),bd (T (p+1) c) = c - sd (p+1) c - T p (bd c):=by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f:=bd ∘ₗ T _) (g:=LinearMap.id - sd _ - T _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,T_single,bd_cone]
    simp only [map_sub,bd_sd]
    simp [T,sd]
  | succ p ih =>
    refine ch_ext (f:=bd ∘ₗ T _) (g:=LinearMap.id - sd _ - T _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,T_single,bd_cone]
    simp only [map_sub,bd_sd,ih,bd_bd,map_zero,sub_zero,sub_self,LinearMap.sub_apply,
      LinearMap.id_apply,LinearMap.comp_apply]
noncomputable def push (w: Fin m → D n): Ch m p →ₗ[ℝ] Ch n p:=
  Finsupp.linearCombination ℝ fun v => Finsupp.single (fun i => aff w (v i)) 1
lemma push_single (w: Fin m → D n) (v: Fin p → D m):
    push w (Finsupp.single v 1) = Finsupp.single (fun i => aff w (v i)) 1:=by simp [push]
lemma push_bd (w: Fin m → D n) (c: Ch m (p+1)): push w (bd c) = bd (push w c):=by
  refine ch_ext (f:=push w ∘ₗ bd) (g:=bd ∘ₗ push w) (fun v => ?_) c
  simp only [LinearMap.comp_apply,push_single,bd_single,map_sum,map_smul]
  rfl
lemma push_cone (w: Fin m → D n) (b: D m) (c: Ch m p):
    push w (cone b c) = cone (aff w b) (push w c):=by
  refine ch_ext (f:=push w ∘ₗ cone b) (g:=cone (aff w b) ∘ₗ push w) (fun v => ?_) c
  simp only [LinearMap.comp_apply,push_single,cone_single]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp
lemma push_sd (w: Fin m → D n): ∀ {p: ℕ} (c: Ch m p),push w (sd p c) = sd p (push w c):=by
  intro p
  induction p with
  | zero => intro c; rfl
  | succ p ih =>
    refine ch_ext (f:=push w ∘ₗ sd _) (g:=sd _ ∘ₗ push w) fun v => ?_
    simp only [LinearMap.comp_apply,push_single,sd_single,push_cone,ih,push_bd]
    rw [bar,← aff_aff]; rfl
lemma push_T (w: Fin m → D n): ∀ {p: ℕ} (c: Ch m p),push w (T p c) = T p (push w c):=by
  intro p
  induction p with
  | zero => intro c; simp [T]
  | succ p ih =>
    refine ch_ext (f:=push w ∘ₗ T _) (g:=T _ ∘ₗ push w) fun v => ?_
    simp only [LinearMap.comp_apply,push_single,T_single,push_cone,ih,push_bd,map_sub,push_sd]
    rw [bar,← aff_aff]; rfl
abbrev Hull (v: Fin p → D n): Set (Fin m → D n):={w | ∀ i,w i ∈ Set.range (aff v)}
abbrev Fine (r: ℝ): Set (Fin p → D n):={w | ∀ i j,dist (w i) (w j) ≤ r}
lemma hull_face (v: Fin (p+1) → D n) (i: Fin (p+1)) (x: D p):
    aff (v ∘ i.succAbove) x ∈ Set.range (aff v):=by
  refine ⟨aff (fun j => vtx (i.succAbove j)) x,?_⟩
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
lemma dist_aff {v: Fin p → D n} {y: D n} {r: ℝ} (h: ∀ i,dist (v i) y ≤ r) (x: D p):
    dist (aff v x) y ≤ r:=by
  have:=(convex_closedBall (y: Fin n → ℝ) r).sum_mem (t:=Finset.univ) (w:=x.1)
    (z:=fun i => (v i).1) (fun i _ => x.2.1 i) x.2.2 fun i _ => h i
  exact this
lemma dist_bar {v: Fin (p+1) → D n} {r: ℝ} (h: v ∈ Fine r) (x: D (p+1)):
    dist (aff v x) (bar v) ≤ p / (p+1) * r:=by
  refine dist_aff (fun i => ?_) x
  change dist (v i).1 (bar v).1 ≤ _
  have h1: (v i).1 - (bar v).1 = (1 / (p+1): ℝ) • ∑ j,((v i).1 - (v j).1):=by
    simp only [bar,aff,ctr,Finset.sum_sub_distrib,smul_sub,Finset.smul_sum]
    congr 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    push_cast
    rw [one_div,mul_comm,inv_mul_cancel₀ (by positivity),one_smul]
  rw [dist_eq_norm,h1,norm_smul,Fin.sum_univ_succAbove _ i,sub_self,zero_add,
    Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r fun j _ => ?_).trans ?_)
  · rw [← dist_eq_norm]; exact h _ _
  · simp
lemma supp_bd {v: Fin (p+1) → D n} {f: Ch n p →ₗ[ℝ] Ch n m}
    {B: Set (Fin m → D n)}
    (h: ∀ i: Fin (p+1),f (Finsupp.single (v ∘ i.succAbove) 1) ∈ Finsupp.supported ℝ ℝ B):
    f (bd (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ B:=by
  rw [bd_single,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (h i)
lemma supp_map {A: Set (Fin p → D n)} {f: Ch n p →ₗ[ℝ] Ch n m} {B: Set (Fin m → D n)}
    (h: ∀ v ∈ A,f (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ B) {c: Ch n p}
    (hc: c ∈ Finsupp.supported ℝ ℝ A): f c ∈ Finsupp.supported ℝ ℝ B:=by
  rw [Finsupp.supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨v,hv,rfl⟩:=hx; exact h v hv
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
lemma supp_cone {b: D n} {A: Set (Fin p → D n)} {B: Set (Fin (p+1) → D n)}
    (h: ∀ v ∈ A,(Fin.cons b v: Fin (p+1) → D n) ∈ B) {c: Ch n p}
    (hc: c ∈ Finsupp.supported ℝ ℝ A): cone b c ∈ Finsupp.supported ℝ ℝ B:=
  supp_map (fun v hv => by rw [cone_single]; exact Finsupp.single_mem_supported ℝ _ (h v hv)) hc
lemma supp_sd {r: ℝ} (hr: 0 ≤ r): ∀ {p: ℕ} (v: Fin p → D n),v ∈ Fine r →
    sd p (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Hull v ∩ Fine ((p - 1: ℝ) / p * r)):=by
  intro p
  induction p with
  | zero =>
    intro v _
    exact Finsupp.single_mem_supported ℝ _ ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ p ih =>
    intro v hv
    rw [sd_single]
    have h1: ((p: ℝ) - 1) / p * r ≤ p / (p+1) * r:=by
      refine mul_le_mul_of_nonneg_right ?_ hr
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · rw [div_le_div_iff₀ (by exact_mod_cast hp) (by positivity)]; nlinarith
    refine supp_cone (A:=Hull v ∩ Fine (((p: ℝ) - 1) / p * r)) (fun w hw => ?_)
      (supp_bd fun i => ?_)
    · have h2: ∀ i,dist (w i) (bar v) ≤ p / (p+1) * r:=fun i => by
        obtain ⟨x,hx⟩:=hw.1 i
        rw [← hx]; exact dist_bar hv x
      have h3: (((p+1: ℕ): ℝ) - 1) / (p+1: ℕ) = p / (p+1):=by push_cast; ring
      rw [h3]
      refine ⟨fun i => ?_,fun i j => ?_⟩
      · refine Fin.cases ⟨_,rfl⟩ (fun i => ?_) i
        simpa using hw.1 i
      · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp only [dist_self]; positivity
        · rw [dist_comm]; simpa using h2 j
        · simpa using h2 i
        · simpa using (hw.2 i j).trans h1
    · refine Finsupp.supported_mono ?_ (ih (v ∘ i.succAbove) fun a b => hv _ _)
      rintro w ⟨hw,hw'⟩
      refine ⟨fun j => ?_,hw'⟩
      obtain ⟨x,hx⟩:=hw j
      rw [← hx]; exact hull_face v i x
lemma fine_ex (v: Fin p → D n): ∃ r: ℝ,0 ≤ r ∧ v ∈ Fine r:=
  ⟨∑ i,∑ j,dist (v i) (v j),by positivity,fun i j =>
    (Finset.single_le_sum (f:=fun j => dist (v i) (v j)) (fun _ _ => dist_nonneg)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun i => ∑ j,dist (v i) (v j))
      (fun _ _ => by positivity) (Finset.mem_univ i))⟩
lemma supp_T: ∀ {p: ℕ} (v: Fin p → D n),
    T p (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Hull v):=by
  intro p
  induction p with
  | zero => intro v; simp [T]
  | succ p ih =>
    intro v
    rw [T_single]
    refine supp_cone (A:=Hull v) (fun w hw i => ?_)
      (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (supp_bd fun i => ?_))
    · refine Fin.cases ⟨_,rfl⟩ (fun i => ?_) i
      simpa using hw i
    · exact Finsupp.single_mem_supported ℝ _ fun i => ⟨vtx i,aff_vtx v i⟩
    · obtain ⟨r,hr,hv⟩:=fine_ex v
      exact Finsupp.supported_mono Set.inter_subset_left (supp_sd hr v hv)
    · refine Finsupp.supported_mono ?_ (ih (v ∘ i.succAbove))
      intro w hw j
      obtain ⟨x,hx⟩:=hw j
      rw [← hx]; exact hull_face v i x
variable {X: Type}
lemma map_eq (f: Fin p → Fin n): (stdSimplex.map f: D p → D n) = aff fun i => vtx (f i):=by
  funext x
  apply Subtype.ext
  funext j
  change FunOnFinite.linearMap ℝ ℝ f x.1 j = _
  simp [aff,vtx,FunOnFinite.linearMap_apply_apply,Pi.single_apply,Finset.sum_filter,eq_comm]
noncomputable def ev (c: (D p → X) → ℝ) (s: D n → X): Ch n p →ₗ[ℝ] ℝ:=
  Finsupp.linearCombination ℝ fun w => c (s ∘ aff w)
lemma ev_single (c: (D p → X) → ℝ) (s: D n → X) (w: Fin p → D n):
    ev c s (Finsupp.single w 1) = c (s ∘ aff w):=by simp [ev]
lemma ev_push (c: (D p → X) → ℝ) (s: D n → X) (w: Fin m → D n) (z: Ch m p):
    ev c (s ∘ aff w) z = ev c s (push w z):=by
  refine ch_ext (f:=ev c _) (g:=ev c s ∘ₗ push w) (fun v => ?_) z
  rw [LinearMap.comp_apply,push_single,ev_single,ev_single]
  exact congrArg c (funext fun x => congrArg s (aff_aff w v x).symm)
lemma ev_zero {c: (D p → X) → ℝ} {s: D n → X} {A: Set (Fin p → D n)}
    (h: ∀ w ∈ A,c (s ∘ aff w) = 0) {z: Ch n p} (hz: z ∈ Finsupp.supported ℝ ℝ A):
    ev c s z = 0:=by
  rw [ev,Finsupp.linearCombination_apply]
  exact Finset.sum_eq_zero fun w hw => by simp only [h w (hz hw),smul_zero]
lemma ev_bd [TopologicalSpace X] {k: ℕ} {c: Cochain X k} (hc: Cocycle c) {s: D n → X}
    (hs: Continuous s) (z: Ch n (k+1 + 1)): ev c s (bd z) = 0:=by
  refine ch_ext (f:=ev c s ∘ₗ bd) (g:=0) (fun v => ?_) z
  rw [LinearMap.comp_apply,bd_single,map_sum,LinearMap.zero_apply,
    ← hc (s ∘ aff v) (hs.comp (continuous_aff v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ev_single,smul_eq_mul,map_eq]
  refine congrArg (fun g => _ * c g) (funext fun x => congrArg s ?_)
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
noncomputable def sdi (N: ℕ): Ch n p → Ch n p:=(sd p)^[N]
lemma sdi_succ (N: ℕ) (c: Ch n p): sdi (N+1) c = sd p (sdi N c):=
  Function.iterate_succ_apply' _ _ _
noncomputable def dm: ℕ → Ch n p → Ch n (p+1)
  | 0,_ => 0
  | N+1,c => dm N c + T p (sdi N c)
lemma sdi_lin (N: ℕ): ∃ f: Ch n p →ₗ[ℝ] Ch n p,∀ c,sdi N c = f c:=by
  induction N with
  | zero => exact ⟨LinearMap.id,fun c => rfl⟩
  | succ N ih => obtain ⟨f,hf⟩:=ih; exact ⟨sd p ∘ₗ f,fun c => by rw [sdi_succ,hf]; rfl⟩
lemma dm_lin (N: ℕ): ∃ f: Ch n p →ₗ[ℝ] Ch n (p+1),∀ c,dm N c = f c:=by
  induction N with
  | zero => exact ⟨0,fun c => rfl⟩
  | succ N ih =>
    obtain ⟨f,hf⟩:=ih
    obtain ⟨g,hg⟩:=sdi_lin (n:=n) (p:=p) N
    exact ⟨f + T p ∘ₗ g,fun c => by rw [dm,hf,hg]; rfl⟩
lemma bd_sdi (N: ℕ) (c: Ch n (p+1)): bd (sdi N c) = sdi N (bd c):=by
  induction N with
  | zero => rfl
  | succ N ih => rw [sdi_succ,sdi_succ,bd_sd,ih]
lemma bd_dm (N: ℕ) (c: Ch n (p+1)): bd (dm N c) = c - sdi N c - dm N (bd c):=by
  induction N with
  | zero => simp [dm,sdi]
  | succ N ih => rw [dm,dm,map_add,ih,bd_T,sdi_succ,bd_sdi]; abel
lemma push_sdi (w: Fin m → D n) (N: ℕ) (c: Ch m p): push w (sdi N c) = sdi N (push w c):=by
  induction N with
  | zero => rfl
  | succ N ih => rw [sdi_succ,sdi_succ,push_sd,ih]
lemma push_dm (w: Fin m → D n) (N: ℕ) (c: Ch m p): push w (dm N c) = dm N (push w c):=by
  induction N with
  | zero => simp [dm]
  | succ N ih => rw [dm,dm,map_add,ih,push_T,push_sdi]
def Small (𝒰: Set (Set X)) (s: D p → X): Prop:=∃ U ∈ 𝒰,∀ x,s x ∈ U
lemma supp_sdi {r: ℝ} (hr: 0 ≤ r) {v: Fin (p+1) → D n} (hv: v ∈ Fine r) (N: ℕ):
    sdi N (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Fine (((p: ℝ) / (p+1)) ^ N * r)):=by
  induction N with
  | zero => exact Finsupp.single_mem_supported ℝ _ (by simpa using hv)
  | succ N ih =>
    rw [sdi_succ]
    refine supp_map (fun w hw => ?_) ih
    refine Finsupp.supported_mono ?_ (supp_sd (by positivity) w hw)
    rintro u ⟨-,hu⟩ i j
    refine (hu i j).trans (le_of_eq ?_)
    push_cast
    ring
lemma small_of_fine [TopologicalSpace X] {𝒰: Set (Set X)} (ho: ∀ U ∈ 𝒰,IsOpen U)
    (hc: ∀ x,∃ U ∈ 𝒰,x ∈ U) {s: D n → X} (hs: Continuous s) (v: Fin (p+1) → D n):
    ∃ m,∀ N ≥ m,
      sdi N (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)} ∧
      T _ (sdi N (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)}:=by
  obtain ⟨δ,hδ,h1⟩:=lebesgue_number_lemma_of_metric_sUnion (s:=(Set.univ: Set (D n)))
    (c:=(s ⁻¹' ·) '' 𝒰) isCompact_univ
    (by rintro _ ⟨U,hU,rfl⟩; exact (ho U hU).preimage hs)
    (fun x _ => by obtain ⟨U,hU,hx⟩:=hc (s x); exact ⟨_,⟨U,hU,rfl⟩,hx⟩)
  obtain ⟨r,hr,hv⟩:=fine_ex v
  have h2: Filter.Tendsto (fun N: ℕ => ((p: ℝ) / (p+1)) ^ N * r) Filter.atTop (nhds (0 * r)):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith))).mul_const r
  rw [zero_mul] at h2
  obtain ⟨m,hm⟩:=Filter.eventually_atTop.1 (h2.eventually_lt_const hδ)
  have h3: ∀ N ≥ m,∀ w ∈ (Fine (((p: ℝ) / (p+1)) ^ N * r): Set (Fin (p+1) → D n)),
      ∀ {q: ℕ} (w': Fin q → D n),(∀ i,w' i ∈ Set.range (aff w)) → Small 𝒰 (s ∘ aff w'):=by
    intro N hN w hw q w' hw'
    obtain ⟨_,⟨U,hU,rfl⟩,h4⟩:=h1 (w 0) trivial
    refine ⟨U,hU,fun x => h4 (lt_of_le_of_lt (dist_aff (fun i => ?_) x) (hm N hN))⟩
    obtain ⟨y,hy⟩:=hw' i
    rw [← hy]
    exact dist_aff (fun j => hw j 0) y
  refine ⟨m,fun N hN => ⟨Finsupp.supported_mono (fun w hw => ?_) (supp_sdi hr hv N),
    supp_map (fun w hw => Finsupp.supported_mono (fun w' hw' => ?_) (supp_T w)) (supp_sdi hr hv N)⟩⟩
  · exact h3 N hN w hw w fun i => ⟨vtx i,aff_vtx w i⟩
  · exact h3 N hN w hw w' hw'
theorem small_acyclic [TopologicalSpace X] {𝒰: Set (Set X)} (ho: ∀ U ∈ 𝒰,IsOpen U)
    (hc: ∀ x,∃ U ∈ 𝒰,x ∈ U) {k: ℕ} {c: Cochain X (k+1)} (hd: Cocycle c)
    (h0: ∀ s,Continuous s → Small 𝒰 s → c s = 0):
    ∃ b: Cochain X k,(∀ s,Continuous s → Small 𝒰 s → b s = 0) ∧
      ∀ s,Continuous s → delta b s = c s:=by
  have hz: ∀ {n: ℕ} {s: D n → X},Continuous s → ∀ {z},
      z ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)} → ev c s z = 0:=fun hs _ h =>
    ev_zero (fun w hw => h0 _ (hs.comp (continuous_aff w)) hw) h
  have h1: ∀ s: Simplex X k,∃ m,Continuous s → ∀ N ≥ m,
      ev c s (dm N (Finsupp.single vtx 1)) = ev c s (dm m (Finsupp.single vtx 1)):=by
    intro s
    by_cases hs: Continuous s
    · obtain ⟨m,hm⟩:=small_of_fine ho hc hs (vtx: Fin (k+1) → D (k+1))
      refine ⟨m,fun _ N hN => ?_⟩
      induction N,hN using Nat.le_induction with
      | base => rfl
      | succ N hN ih => rw [dm,map_add,ih,hz hs (hm N hN).2,add_zero]
    · exact ⟨0,fun h => absurd h hs⟩
  choose m hm using h1
  refine ⟨fun s => ev c s (dm (m s) (Finsupp.single vtx 1)),fun s hs hsm => ?_,fun s hs => ?_⟩
  · refine ev_zero (A:=Set.univ) (fun w _ => h0 _ (hs.comp (continuous_aff w)) ?_)
      (by simp [Finsupp.supported_univ])
    obtain ⟨U,hU,h⟩:=hsm
    exact ⟨U,hU,fun x => h _⟩
  · obtain ⟨M,hM⟩:=small_of_fine ho hc hs (vtx: Fin (k+1 + 1) → D (k+1 + 1))
    let N:=M + ∑ i: Fin (k + 2),m (s ∘ stdSimplex.map i.succAbove)
    have hN: ∀ i: Fin (k + 2),m (s ∘ stdSimplex.map i.succAbove) ≤ N:=fun i =>
      (Finset.single_le_sum (f:=fun i: Fin (k + 2) => m (s ∘ stdSimplex.map i.succAbove))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    obtain ⟨f,hf⟩:=dm_lin (n:=k+1 + 1) (p:=k+1) N
    have h2: delta (fun s => ev c s (dm (m s) (Finsupp.single vtx 1))) s =
        ev c s (dm N (bd (Finsupp.single vtx 1))):=by
      rw [hf,bd_single,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3: Continuous (s ∘ stdSimplex.map i.succAbove: Simplex X k):=by
        rw [map_eq]; exact hs.comp (continuous_aff _)
      beta_reduce
      rw [← hm _ h3 N (hN i),map_smul,map_smul,smul_eq_mul,← hf]
      congr 1
      rw [map_eq,ev_push,push_dm,push_single]
      simp only [aff_vtx]
      rfl
    have h4:=bd_dm N (Finsupp.single (vtx: Fin (k+1 + 1) → D (k+1 + 1)) (1: ℝ))
    have h5: dm N (bd (Finsupp.single (vtx: Fin (k+1 + 1) → D (k+1 + 1)) (1: ℝ))) =
        Finsupp.single vtx 1 - sdi N (Finsupp.single vtx 1) - bd (dm N (Finsupp.single vtx 1)):=by
      rw [h4]; abel
    rw [h2,h5,map_sub,map_sub,ev_bd hd hs,hz hs (hM N (Nat.le_add_right _ _)).1,ev_single]
    simp only [sub_zero]
    exact congrArg c (funext fun x => congrArg s (aff_id x))
end MO362233Small
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y: Type} {p q r m n l: ℕ}
noncomputable def δ: Cochain X p →ₗ[ℝ] Cochain X (p+1) where
  toFun:=delta
  map_add' u v:=by
    funext s; simp only [delta,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a u:=by
    funext s
    simp only [delta,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
lemma delta_ev (c: Cochain X p) (s: D n → X) (w: Fin (p+1 + 1) → D n):
    delta c (s ∘ aff w) = ev c s (bd (Finsupp.single w 1)):=by
  rw [bd_single,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ev_single,smul_eq_mul,map_eq]
  refine congrArg (fun g => _ * c g) (funext fun x => congrArg s ?_)
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
lemma δ_apply (c: Cochain X p) (s: Simplex X (p+1)):
    δ c s = ∑ i: Fin (p + 2),(-1: ℝ) ^ i.val * c (s ∘ stdSimplex.map i.succAbove):=rfl
lemma ev_delta (c: Cochain X p) (s: D n → X) (z: Ch n (p+1 + 1)):
    ev (delta c) s z = ev c s (bd z):=
  ch_ext (f:=ev (delta c) s) (g:=ev c s ∘ₗ bd) (fun w => by
    rw [ev_single,delta_ev]; rfl) z
@[simp] lemma δδ (c: Cochain X p): δ (δ c) = 0:=by
  funext s
  have h: s = s ∘ aff vtx:=funext fun x => congrArg s (aff_id x).symm
  change delta (delta c) s = 0
  rw [h,delta_ev,ev_delta,bd_bd,map_zero]
noncomputable def cu (n: ℕ): Cochain X p →ₗ[ℝ] Cochain X q →ₗ[ℝ] Cochain X n:=
  LinearMap.mk₂ ℝ (fun u v s => u (ps s fun t => t) * v (ps s fun t => p + t))
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _) (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)
lemma cu_apply (u: Cochain X p) (v: Cochain X q) (s: Simplex X n):
    cu n u v s = u (ps s fun t => t) * v (ps s fun t => p + t):=rfl
lemma ps_ps (s: Simplex X n) (f g: ℕ → ℕ) (h: ∀ t ≤ l,g t ≤ m):
    (ps (ps s f: Simplex X m) g: Simplex X l) = ps s fun t => f (g t):=by
  refine (pl_pl _ _ _).trans (congrArg (pl s) (funext fun i => Fin.ext ?_))
  simp only [Function.comp_apply,min_eq_left (h i (by omega))]
lemma ps_id (s: Simplex X n): ps s (fun t => t) = s:=by
  funext x
  have: (fun i: Fin (n+1) => (⟨min (i: ℕ) n,by omega⟩: Fin (n+1))) = id:=
    funext fun i => Fin.ext (min_eq_left (by omega))
  simp only [ps,pl,this,Function.comp_apply,stdSimplex.map_id_apply]
lemma cu_assoc (u: Cochain X p) (v: Cochain X q) (w: Cochain X r) (hm: m = p + q)
    (hl: l = q + r) (hn: n = p + q + r): cu n (cu m u v) w = cu n u (cu l v w):=by
  funext s
  simp only [cu_apply]
  rw [ps_ps _ _ _ (by omega),ps_ps _ _ _ (by omega),ps_ps _ _ _ (by omega),ps_ps _ _ _ (by omega),
    mul_assoc,hm]
  simp only [add_assoc]
lemma δ_cu (hn: n = p + q) (u: Cochain X p) (v: Cochain X q):
    δ (cu n u v) = cu (n+1) (δ u) v + (-1: ℝ) ^ p • cu (n+1) u (δ v):=by
  subst hn
  funext s
  have h: ∀ {m: ℕ} (f: ℕ → ℕ) (hf: ∀ t ≤ m,f t ≤ p + q+1),
      (ps s f: Simplex X m) = pl s fun i => ⟨f i,by have:=hf i (by omega); omega⟩:=fun f hf =>
    congrArg (pl s) (funext fun i => Fin.ext (min_eq_left (hf i (by omega))))
  have h1:=delta_cup u v s
  have h2: cup u v = cu (p + q) u v:=by
    funext s
    have h: ∀ {m: ℕ} (f: ℕ → ℕ) (hf: ∀ t ≤ m,f t ≤ p + q),
        (ps s f: Simplex X m) = pl s fun i => ⟨f i,by have:=hf i (by omega); omega⟩:=fun f hf =>
      congrArg (pl s) (funext fun i => Fin.ext (min_eq_left (hf i (by omega))))
    rw [cu_apply,h _ (by omega),h _ (by omega)]
    rfl
  rw [h2] at h1
  refine h1.trans ?_
  simp only [Pi.add_apply,Pi.smul_apply,cu_apply,smul_eq_mul]
  rw [h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
  rfl
noncomputable def cut (A: Set X): Cochain X p →ₗ[ℝ] Cochain X p where
  toFun c s:=A.indicator 1 (s (vtx 0)) * c s
  map_add' _ _:=funext fun _ => mul_add _ _ _
  map_smul' _ _:=funext fun _ => mul_left_comm _ _ _
lemma cut_apply (A: Set X) (c: Cochain X p) (s: Simplex X p):
    cut A c s = A.indicator 1 (s (vtx 0)) * c s:=rfl
lemma cut_compl (A: Set X) (c: Cochain X p): cut A c + cut Aᶜ c = c:=by
  funext s
  simp only [Pi.add_apply,cut_apply,← add_mul]
  by_cases h: s (vtx 0) ∈ A <;> simp [h]
noncomputable def chi (A: Set X): Cochain X 0:=cut A fun _ => 1
lemma ps_vtx (s: Simplex X n) (f: ℕ → ℕ): (ps s f: Simplex X m) (vtx 0) =
    s (vtx ⟨min (f 0) n,by omega⟩):=by
  change s (stdSimplex.map _ _) = _
  rw [map_eq,aff_vtx]; rfl
lemma cu_chi (A: Set X) (c: Cochain X p): cu p (chi A) c = cut A c:=by
  funext s
  simp only [chi,cut_apply,cu_apply,ps_vtx,mul_one,zero_add,ps_id]
  congr 3
lemma δ_cut (A: Set X) (c: Cochain X p):
    δ (cut A c) = cu (p+1) (δ (chi A)) c + cut A (δ c):=by
  rw [← cu_chi,δ_cu (by omega),cu_chi]; simp
noncomputable def pull (g: Y → X): Cochain X p →ₗ[ℝ] Cochain Y p where
  toFun c s:=c (g ∘ s)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma δ_pull (g: Y → X) (c: Cochain X p): δ (pull g c) = pull g (δ c):=rfl
lemma pull_cu (g: Y → X) (u: Cochain X p) (v: Cochain X q):
    pull g (cu n u v) = cu n (pull g u) (pull g v):=rfl
variable [TopologicalSpace X] [TopologicalSpace Y]
def Van (c: Cochain X p) (x: X): Prop:=
  ∃ U,IsOpen U ∧ x ∈ U ∧ ∀ s,Continuous s → (∀ t,s t ∈ U) → c s = 0
def V (O: Set X): Submodule ℝ (Cochain X p) where
  carrier:={c | ∀ x ∈ O,Van c x}
  add_mem' {a b} ha hb x hx:=by
    obtain ⟨U,hU,hxU,h⟩:=ha x hx
    obtain ⟨U',hU',hxU',h'⟩:=hb x hx
    exact ⟨U ∩ U',hU.inter hU',⟨hxU,hxU'⟩,fun s hs hst => by
      rw [Pi.add_apply,h s hs fun t => (hst t).1,h' s hs fun t => (hst t).2,add_zero]⟩
  zero_mem' _ _:=⟨univ,isOpen_univ,trivial,fun _ _ _ => rfl⟩
  smul_mem' a b hb x hx:=by
    obtain ⟨U,hU,hxU,h⟩:=hb x hx
    exact ⟨U,hU,hxU,fun s hs hst => by rw [Pi.smul_apply,h s hs hst,smul_zero]⟩
lemma V_mono {O O': Set X} (h: O ⊆ O'): (V O': Submodule ℝ (Cochain X p)) ≤ V O:=
  fun _ hc x hx => hc x (h hx)
lemma V_sub {O O': Set X} {c: Cochain X p} (hc: c ∈ V O') (h: ∀ x ∈ O,x ∈ O'): c ∈ V O:=
  V_mono h hc
lemma V_pt {c: Cochain X p} {x: X}: c ∈ V {x} ↔ Van c x:=
  ⟨fun h => h x rfl,fun h y hy => by rwa [mem_singleton_iff.1 hy]⟩
lemma V_union {O O': Set X} {c: Cochain X p} (h: c ∈ V O) (h': c ∈ V O'): c ∈ V (O ∪ O'):=
  fun x hx => hx.elim (h x) (h' x)
lemma V_δ {O: Set X} {c: Cochain X p} (h: c ∈ V O): δ c ∈ V O:=fun x hx => by
  obtain ⟨U,hU,hxU,h⟩:=h x hx
  refine ⟨U,hU,hxU,fun s hs hst => ?_⟩
  rw [δ_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h _ (hs.comp (stdSimplex.continuous_map _)) fun t => hst _,mul_zero]
lemma V_cul {O: Set X} {u: Cochain X p} (h: u ∈ V O) (v: Cochain X q): cu n u v ∈ V O:=
  fun x hx => by
    obtain ⟨U,hU,hxU,h⟩:=h x hx
    exact ⟨U,hU,hxU,fun s hs hst => by
      rw [cu_apply,h _ (continuous_ps hs _) fun t => hst _,zero_mul]⟩
lemma V_cur {O: Set X} (u: Cochain X p) {v: Cochain X q} (h: v ∈ V O): cu n u v ∈ V O:=
  fun x hx => by
    obtain ⟨U,hU,hxU,h⟩:=h x hx
    exact ⟨U,hU,hxU,fun s hs hst => by
      rw [cu_apply,h _ (continuous_ps hs _) fun t => hst _,mul_zero]⟩
lemma V_cut {O: Set X} (A: Set X) {c: Cochain X p} (h: c ∈ V O): cut A c ∈ V O:=by
  rw [← cu_chi]; exact V_cur _ h
lemma V_cut_compl (A: Set X) (c: Cochain X p): cut A c ∈ V (closure A)ᶜ:=fun x hx =>
  ⟨(closure A)ᶜ,isClosed_closure.isOpen_compl,hx,fun s _ hst => by
    rw [cut_apply,indicator_of_notMem fun h => hst _ (subset_closure h),zero_mul]⟩
lemma V_cut' {O A: Set X} {c: Cochain X p} (h: c ∈ V (O ∩ closure A)): cut A c ∈ V O:=
  V_mono (fun x hx => by
    by_cases h: x ∈ closure A
    exacts [Or.inl ⟨hx,h⟩,Or.inr h]) (V_union (V_cut A h) (V_cut_compl A c))
lemma V_pull {O: Set X} {c: Cochain X p} (h: c ∈ V O) {g: Y → X} {O': Set Y} (hO': IsOpen O')
    (hg: ContinuousOn g O'): pull g c ∈ V (O' ∩ g ⁻¹' O):=fun y hy => by
  obtain ⟨U,hU,hxU,h⟩:=h _ hy.2
  refine ⟨O' ∩ g ⁻¹' U,hg.isOpen_inter_preimage hO' hU,⟨hy.1,hxU⟩,fun s hs hst => ?_⟩
  exact h _ (hg.comp_continuous hs fun t => (hst t).1) fun t => (hst t).2
lemma V_open {c: Cochain X p}: ∃ O,IsOpen O ∧ c ∈ V O ∧ ∀ x,Van c x → x ∈ O:=by
  refine ⟨{x | Van c x},isOpen_iff_forall_mem_open.2 ?_,fun x hx => hx,fun x hx => hx⟩
  rintro x ⟨U,hU,hx,h⟩
  exact ⟨U,fun y hy => ⟨U,hU,hy,h⟩,hU,hx⟩
noncomputable def Cy (O S: Set X) (p: ℕ): Submodule ℝ (Cochain X p):=V (O \ S) ⊓ (V O).comap δ
noncomputable def Ex (O S: Set X): ∀ p,Submodule ℝ (Cochain X p)
  | 0 => V O
  | _ + 1 => V O ⊔ (V (O \ S)).map δ
lemma mem_Ex {O S: Set X} {c: Cochain X (p+1)}:
    c ∈ Ex O S (p+1) ↔ ∃ b ∈ V (O \ S),c - δ b ∈ V O:=by
  rw [Ex,Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,by simpa using hy⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨_,h,_,⟨b,hb,rfl⟩,by simp⟩
lemma V_le_Ex (O S: Set X): ∀ p,V O ≤ Ex O S p
  | 0 => le_rfl
  | _ + 1 => le_sup_left
lemma Ex_le_Cy (O S: Set X): ∀ p,Ex O S p ≤ Cy O S p
  | 0 => fun c hc => ⟨V_mono sdiff_subset hc,V_δ hc⟩
  | p+1 => sup_le (fun c hc => ⟨V_mono sdiff_subset hc,V_δ hc⟩) (by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨V_δ hb,by simp⟩)
lemma Ex_mono {O S S': Set X} (h: O ∩ S ⊆ S'): ∀ p,Ex O S p ≤ Ex O S' p
  | 0 => le_rfl
  | _ + 1 => sup_le_sup_left (Submodule.map_mono (V_mono (O:=O \ S') (O':=O \ S) fun _ hx =>
      ⟨hx.1,fun hS => hx.2 (h ⟨hx.1,hS⟩)⟩)) _
theorem lift {S: Set X} (hS: IsClosed S): ∀ {p: ℕ} {c: Cochain X p},c ∈ Cy univ S p →
    ∃ c': Cochain X p,Cocycle c' ∧ (∀ s,Continuous s → (∀ t,s t ∉ S) → c' s = 0) ∧
      c' - c ∈ Ex univ S p:=by
  classical
  intro p c hc
  obtain ⟨hc1,hc2⟩:=hc
  obtain ⟨c₁,h1,h2⟩: ∃ c₁: Cochain X p,Cocycle c₁ ∧ c₁ - c ∈ V univ:=by
    let 𝒰: Set (Set X):={U | IsOpen U ∧ ∀ s,Continuous s → (∀ t,s t ∈ U) → δ c s = 0}
    let c₀: Cochain X p:=fun s => if Small 𝒰 s then c s else 0
    have h0: ∀ s: Simplex X (p+1),Continuous s → Small 𝒰 s → δ c₀ s = 0:=by
      rintro s hs ⟨U,hU,h⟩
      rw [← hU.2 s hs h,δ_apply,δ_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos ⟨U,hU,fun t => h _⟩)
    have h3: ∀ x,∃ U ∈ 𝒰,x ∈ U:=fun x => by
      obtain ⟨U,hU,hx,h⟩:=hc2 x trivial; exact ⟨U,⟨hU,h⟩,hx⟩
    obtain ⟨e,he,he'⟩:=small_acyclic (fun U hU => hU.1) h3
      (fun s _ => congrFun (δδ c₀) s) h0
    refine ⟨c₀ - e,fun s hs => ?_,fun x _ => ?_⟩
    · change δ (c₀ - e) s = 0
      rw [map_sub,Pi.sub_apply,sub_eq_zero]; exact (he' s hs).symm
    · obtain ⟨U,hU,hx⟩:=h3 x
      refine ⟨U,hU.1,hx,fun s hs h => ?_⟩
      rw [Pi.sub_apply,Pi.sub_apply,he s hs ⟨U,hU,h⟩]
      simp only [c₀]
      rw [if_pos ⟨U,hU,h⟩,sub_zero,sub_self]
  have h3: c₁ ∈ V Sᶜ:=by
    have:=(V Sᶜ).add_mem (V_mono (subset_univ _) h2)
      (V_mono (O':=univ \ S) (fun x hx => ⟨trivial,hx⟩) hc1)
    simpa using this
  let ι: ↥Sᶜ → X:=Subtype.val
  have hι: Continuous ι:=continuous_subtype_val
  let 𝒱: Set (Set ↥Sᶜ):={U | IsOpen U ∧ ∀ s,Continuous s → (∀ t,s t ∈ U) → c₁ (ι ∘ s) = 0}
  have h4: ∀ x,∃ U ∈ 𝒱,x ∈ U:=fun x => by
    obtain ⟨U,hU,hx,h⟩:=h3 x.1 x.2
    exact ⟨ι ⁻¹' U,⟨hU.preimage hι,fun s hs hst => h _ (hι.comp hs) hst⟩,hx⟩
  cases p with
  | zero =>
    refine ⟨c₁,h1,fun s hs hst => ?_,h2⟩
    obtain ⟨U,hU,hx⟩:=h4 ⟨s (vtx 0),hst _⟩
    refine hU.2 (fun t => ⟨s t,hst t⟩) (hs.subtype_mk _) fun t => ?_
    have: t = vtx 0:=Subsingleton.elim _ _
    rw [this]; exact hx
  | succ p =>
    obtain ⟨b,hb,hb'⟩:=small_acyclic (c:=pull ι c₁) (fun U hU => hU.1) h4
      (fun s hs => h1 (ι ∘ s) (hι.comp hs)) (fun s hs ⟨U,hU,h⟩ => hU.2 s hs h)
    let b': Cochain X p:=fun s => if h: ∀ t,s t ∉ S then b fun t => ⟨s t,h t⟩ else 0
    have h5: b' ∈ V (univ \ S):=fun x hx => by
      obtain ⟨U,hU,hxU⟩:=h4 ⟨x,hx.2⟩
      refine ⟨ι '' U,hS.isOpen_compl.isOpenMap_subtype_val _ hU.1,⟨_,hxU,rfl⟩,fun s hs hst => ?_⟩
      have h: ∀ t,s t ∉ S:=fun t => by obtain ⟨y,_,hy⟩:=hst t; rw [← hy]; exact y.2
      simp only [b']
      rw [dif_pos h]
      refine hb _ (hs.subtype_mk _) ⟨U,hU,fun t => ?_⟩
      obtain ⟨y,hy,hy'⟩:=hst t
      convert hy
      exact Subtype.ext hy'.symm
    refine ⟨c₁ - δ b',fun s hs => ?_,fun s hs hst => ?_,mem_Ex.2 ⟨-b',neg_mem h5,?_⟩⟩
    · change δ (c₁ - δ b') s = 0
      rw [map_sub,δδ,sub_zero]; exact h1 s hs
    · rw [Pi.sub_apply,sub_eq_zero]
      refine (hb' (fun t => ⟨s t,hst t⟩) (hs.subtype_mk _)).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      have h6: ∀ t,(s ∘ stdSimplex.map i.succAbove) t ∉ S:=fun t => hst _
      simp only [b']
      rw [dif_pos h6]; rfl
    · convert h2 using 1
      rw [map_neg]; abel
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y: Type} {p q r m n l k: ℕ}
noncomputable def Q: ∀ p,(Fin p → D n) → (Fin p → D n) → Ch n (p+1)
  | 0,_,_ => 0
  | p+1,a,b => cone (a 0) (Finsupp.single b 1 - Finsupp.single a 1 -
      ∑ i: Fin (p+1),(-1: ℝ) ^ (i: ℕ) • Q p (a ∘ i.succAbove) (b ∘ i.succAbove))
lemma bd_Q: ∀ (p: ℕ) (a b: Fin (p+1) → D n),bd (Q (p+1) a b) =
    Finsupp.single b 1 - Finsupp.single a 1 -
      ∑ i: Fin (p+1),(-1: ℝ) ^ (i: ℕ) • Q p (a ∘ i.succAbove) (b ∘ i.succAbove):=by
  intro p
  induction p with
  | zero =>
    intro a b
    have: ∀ i: Fin (0+1),b ∘ i.succAbove = a ∘ i.succAbove:=fun i => Subsingleton.elim _ _
    rw [Q,bd_cone]
    simp [Q,this,bd_single]
  | succ p ih =>
    intro a b
    let φ: Ch (p+1 + 1) p →ₗ[ℝ] Ch n (p+1):=Finsupp.linearCombination ℝ fun w =>
      Q p (fun i => aff a (w i)) (fun i => aff b (w i))
    have h: φ (bd (bd (Finsupp.single vtx 1))) = 0:=by rw [bd_bd,map_zero]
    suffices hz: bd (Finsupp.single b 1 - Finsupp.single a 1 - ∑ i: Fin (p+1 + 1),
        (-1: ℝ) ^ (i: ℕ) • Q (p+1) (a ∘ i.succAbove) (b ∘ i.succAbove)) = 0 by
      rw [Q,bd_cone,hz,map_zero,sub_zero]
    rw [map_sub,map_sub,map_sum,bd_single,bd_single]
    simp only [map_smul,ih,smul_sub,Finset.sum_sub_distrib]
    rw [show ∀ x y z: Ch n (p+1),x - y - (x - y - z) = z by intros; abel]
    simp only [bd_single,map_sum,map_smul,φ,Finsupp.linearCombination_single,one_smul,
      Function.comp_apply,aff_vtx] at h
    exact h
lemma push_Q (w: Fin m → D n): ∀ (p: ℕ) (a b: Fin p → D m),
    push w (Q p a b) = Q p (fun i => aff w (a i)) (fun i => aff w (b i)):=by
  intro p
  induction p with
  | zero => intro a b; simp [Q]
  | succ p ih =>
    intro a b
    simp only [Q,push_cone,map_sub,map_sum,map_smul,push_single,ih]
    rfl
noncomputable def sl (s: D n → Y) (u: Fin m → D n) (h: Fin m → ℝ) (w: D m): Y × ℝ:=
  (s (aff u w),∑ j,w.1 j * h j)
lemma sl_aff (s: D n → Y) (u: Fin m → D n) (h: Fin m → ℝ) (f: Fin l → Fin m):
    sl s u h ∘ aff (fun i => vtx (f i)) = sl s (fun i => u (f i)) fun i => h (f i):=by
  funext w
  refine Prod.ext (congrArg s ?_) ?_
  · rw [← aff_aff]; simp only [aff_vtx]
  · simp only [sl,Function.comp_apply,aff,vtx,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
lemma sl_const (s: D n → Y) (t: ℝ): sl s vtx (fun _ => t) = fun w => (s w,t):=by
  funext w
  refine Prod.ext (congrArg s (aff_id w)) ?_
  simp only [sl,← Finset.sum_mul,w.2.2,one_mul]
variable [TopologicalSpace X] [TopologicalSpace Y]
lemma continuous_sl {s: D n → Y} (hs: Continuous s) (u: Fin m → D n) (h: Fin m → ℝ):
    Continuous (sl s u h):=
  (hs.comp (continuous_aff u)).prodMk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
lemma Ex_pull {O S: Set X} {O' S': Set Y} {g: Y → X} (hO': IsOpen O') (hg: ContinuousOn g O')
    (h: O' ⊆ g ⁻¹' O) (h': O' ∩ g ⁻¹' S ⊆ S'): ∀ {p: ℕ} {c: Cochain X p},c ∈ Ex O S p →
      pull g c ∈ Ex O' S' p
  | 0,_,hc => V_mono (O:=O') (O':=O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx,h hx⟩) (V_pull hc hO' hg)
  | p+1,c,hc => by
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hc
    exact mem_Ex.2 ⟨pull g b,V_mono (O:=O' \ S') (O':=O' ∩ g ⁻¹' (O \ S))
      (fun x hx => ⟨hx.1,h hx.1,fun hS => hx.2 (h' ⟨hx.1,hS⟩)⟩) (V_pull hb hO' hg),
      V_mono (O:=O') (O':=O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx,h hx⟩) (V_pull hb' hO' hg)⟩
lemma Cy_pull {O S: Set X} {O' S': Set Y} {g: Y → X} (hO': IsOpen O') (hg: ContinuousOn g O')
    (h: O' ⊆ g ⁻¹' O) (h': O' ∩ g ⁻¹' S ⊆ S') {c: Cochain X p} (hc: c ∈ Cy O S p):
    pull g c ∈ Cy O' S' p:=
  ⟨V_mono (O:=O' \ S') (O':=O' ∩ g ⁻¹' (O \ S))
      (fun x hx => ⟨hx.1,h hx.1,fun hS => hx.2 (h' ⟨hx.1,hS⟩)⟩) (V_pull hc.1 hO' hg),
    V_mono (O:=O') (O':=O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx,h hx⟩) (V_pull (c:=δ c) hc.2 hO' hg)⟩
theorem hom {K: Set Y} (hK: IsClosed K) {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy univ (K ×ˢ univ) p)
    (t₀ t₁: ℝ): pull (fun y => (y,t₁)) c - pull (fun y => (y,t₀)) c ∈ Ex univ K p:=by
  obtain ⟨c',h1,h2,h3⟩:=lift (hK.prod isClosed_univ) hc
  suffices h: pull (fun y => (y,t₁)) c' - pull (fun y => (y,t₀)) c' ∈ Ex univ K p by
    have h4: ∀ t: ℝ,pull (fun y => (y,t)) (c' - c) ∈ Ex univ K p:=fun t =>
      Ex_pull (g:=fun y: Y => (y,t)) (O':=univ) (S':=K) (O:=univ) (S:=K ×ˢ univ)
        isOpen_univ (Continuous.continuousOn (by fun_prop)) (fun _ _ => trivial)
        (fun x hx => hx.2.1) h3
    have:=(Ex univ K p).add_mem ((Ex univ K p).sub_mem h (h4 t₁)) (h4 t₀)
    simpa using this
  let u: ∀ N,Fin (N + N) → D N:=fun N => Fin.append vtx vtx
  let ht: ∀ N,Fin (N + N) → ℝ:=fun N => Fin.append (fun _ => t₀) fun _ => t₁
  let a: ∀ N,Fin N → D (N + N):=fun N i => vtx (Fin.castAdd N i)
  let b: ∀ N,Fin N → D (N + N):=fun N i => vtx (Fin.natAdd N i)
  have key: ∀ s: Simplex Y p,Continuous s → c' (fun w => (s w,t₁)) - c' (fun w => (s w,t₀)) =
      ∑ i: Fin (p+1),(-1: ℝ) ^ (i: ℕ) * ev c' (sl s (u _) (ht _))
        (Q p (a _ ∘ i.succAbove) (b _ ∘ i.succAbove)):=by
    intro s hs
    have h4:=ev_bd h1 (continuous_sl hs (u (p+1)) (ht (p+1))) (Q (p+1) (a _) (b _))
    rw [bd_Q,map_sub,map_sub,ev_single,ev_single,sub_eq_zero,map_sum] at h4
    simp only [map_smul,smul_eq_mul] at h4
    rw [← h4]
    simp only [a,b]
    rw [sl_aff,sl_aff]
    simp only [u,ht,Fin.append_left,Fin.append_right,sl_const]
  cases p with
  | zero =>
    refine fun x _ => ⟨univ,isOpen_univ,trivial,fun s hs _ => ?_⟩
    refine (key s hs).trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [Q,map_zero,mul_zero]
  | succ k =>
    let B: Cochain Y k:=fun s => ev c' (sl s (u _) (ht _)) (Q (k+1) (a _) (b _))
    refine mem_Ex.2 ⟨B,fun x hx => ⟨Kᶜ,hK.isOpen_compl,hx.2,fun s hs hst => ?_⟩,fun x _ =>
      ⟨univ,isOpen_univ,trivial,fun s hs _ => sub_eq_zero.2 ((key s hs).trans ?_)⟩⟩
    · refine ev_zero (A:=univ) (fun w _ => h2 _ ((continuous_sl hs _ _).comp (continuous_aff w))
        fun t ht => hst _ ht.1) (by simp [Finsupp.supported_univ])
    · rw [δ_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      let f: Fin (k+1 + (k+1)) → Fin (k+1 + 1 + (k+1 + 1)):=
        Fin.append (fun j => Fin.castAdd _ (i.succAbove j)) fun j => Fin.natAdd _ (i.succAbove j)
      have h5: sl (s ∘ stdSimplex.map i.succAbove) (u (k+1)) (ht (k+1)) =
          sl s (u _) (ht _) ∘ aff fun j => vtx (f j):=by
        have h6: ∀ j,ht (k+1) j = ht (k+1 + 1) (f j):=fun j => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
            simp only [ht,f,Fin.append_left,Fin.append_right]
        rw [sl_aff,map_eq]
        funext w
        refine Prod.ext (congrArg s ?_) (by simp only [sl,h6])
        rw [← aff_aff]
        refine congrArg (fun g => aff g w) (funext fun j => ?_)
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp only [u,f,Fin.append_left,Fin.append_right,aff_vtx]
      simp only [B]
      rw [h5,ev_push,push_Q]
      simp only [a,b,aff_vtx,f,Fin.append_left,Fin.append_right,Function.comp_def]
lemma hom_map {F: Y × ℝ → X} (hF: Continuous F) {S: Set X} {K: Set Y} (hK: IsClosed K)
    (hS: ∀ y t,F (y,t) ∈ S → y ∈ K) {c: Cochain X p} (hc: c ∈ Cy univ S p) (t₀ t₁: ℝ):
    pull (fun y => F (y,t₁)) c - pull (fun y => F (y,t₀)) c ∈ Ex univ K p:=
  hom hK (Cy_pull (g:=F) (O:=univ) (O':=univ) (S:=S) (S':=K ×ˢ univ) isOpen_univ
    hF.continuousOn (fun _ _ => trivial)
    (fun y hy => ⟨hS _ _ hy.2,trivial⟩) hc) t₀ t₁
lemma slice {K: Set Y} (hK: IsClosed K) {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy univ (K ×ˢ univ) p)
    (t: ℝ): c - pull (fun y => (y.1,t)) c ∈ Ex univ (K ×ˢ univ) p:=by
  have:=hom_map (F:=fun y: (Y × ℝ) × ℝ => (y.1.1,t + y.2 * (y.1.2 - t))) (by fun_prop)
    (K:=K ×ˢ univ) (hK.prod isClosed_univ) (fun y t h => ⟨h.1,trivial⟩) hc 0 1
  simp only [zero_mul,one_mul,add_zero,add_sub_cancel] at this
  exact this
lemma slice_on {K: Set Y} (hK: IsClosed K) {I: Set ℝ} (hI: IsOpen I) {κ κ': ℝ → ℝ}
    (h1: Continuous κ) (h2: ContinuousOn κ' I) (h3: ∀ t,κ t ∈ I) (h4: ∀ t ∈ I,κ (κ' t) = t)
    {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy (univ ×ˢ I) (K ×ˢ univ) p) {t: ℝ} (ht: t ∈ I):
    c - pull (fun y => (y.1,t)) c ∈ Ex (univ ×ˢ I) (K ×ˢ univ) p:=by
  have h5:=slice hK (Cy_pull (g:=fun y: Y × ℝ => (y.1,κ y.2)) (O':=univ)
    (O:=univ ×ˢ I) (S:=K ×ˢ univ) (S':=K ×ˢ univ) isOpen_univ (by fun_prop) (fun y _ => ⟨trivial,h3 _⟩)
    (fun y hy => ⟨hy.2.1,trivial⟩) hc) (κ' t)
  have h6:=Ex_pull (g:=fun y: Y × ℝ => (y.1,κ' y.2)) (O':=univ ×ˢ I) (S':=K ×ˢ univ)
    (O:=univ) (S:=K ×ˢ univ) (isOpen_univ.prod hI) (continuous_fst.continuousOn.prodMk
      (h2.comp continuous_snd.continuousOn fun y hy => hy.2)) (fun _ _ => trivial)
    (fun y hy => ⟨hy.2.1,trivial⟩) h5
  have h7: c - pull (fun y: Y × ℝ => (y.1,κ (κ' y.2))) c ∈ V (univ ×ˢ I):=fun x hx =>
    ⟨_,isOpen_univ.prod hI,hx,fun s _ hs => by
      have: (fun y: Y × ℝ => (y.1,κ (κ' y.2))) ∘ s = s:=funext fun t =>
        Prod.ext rfl (h4 _ (hs t).2)
      change c s - c (_ ∘ s) = 0
      rw [this,sub_self]⟩
  have h8:=(Ex _ _ p).add_mem h6 (V_le_Ex _ (K ×ˢ univ) p h7)
  convert h8 using 1
  have h9: pull (fun y: Y × ℝ => (y.1,κ' y.2)) (pull (fun y: Y × ℝ => (y.1,κ' t))
      (pull (fun y: Y × ℝ => (y.1,κ y.2)) c)) = pull (fun y => (y.1,t)) c:=by
    change pull (fun y: Y × ℝ => (y.1,κ (κ' t))) c = _
    rw [h4 t ht]
  rw [map_sub,h9]
  change _ = pull (fun y: Y × ℝ => (y.1,κ (κ' y.2))) c - _ + (c - _)
  abel
lemma slice_lt {K: Set Y} (hK: IsClosed K) {a t: ℝ} (ht: t < a)
    {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy (univ ×ˢ Iio a) (K ×ˢ univ) p):
    c - pull (fun y => (y.1,t)) c ∈ Ex (univ ×ˢ Iio a) (K ×ˢ univ) p:=
  slice_on hK isOpen_Iio (κ:=fun x => a - Real.exp x) (κ':=fun x => Real.log (a - x))
    (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => (sub_pos.2 hx).ne')
    (fun x => by simpa using Real.exp_pos x)
    (fun x hx => by rw [Real.exp_log (sub_pos.2 hx)]; ring) hc ht
lemma slice_gt {K: Set Y} (hK: IsClosed K) {a t: ℝ} (ht: a < t)
    {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy (univ ×ˢ Ioi a) (K ×ˢ univ) p):
    c - pull (fun y => (y.1,t)) c ∈ Ex (univ ×ˢ Ioi a) (K ×ˢ univ) p:=
  slice_on hK isOpen_Ioi (κ:=fun x => a + Real.exp x) (κ':=fun x => Real.log (x - a))
    (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => (sub_pos.2 hx).ne')
    (fun x => by simpa using Real.exp_pos x)
    (fun x hx => by rw [Real.exp_log (sub_pos.2 hx)]; ring) hc ht
lemma extend {O S A: Set X} (hA: closure A ⊆ O): ∀ {p: ℕ} {e: Cochain X p},e ∈ Ex O S p →
    ∃ e',δ e' = 0 ∧ e' ∈ V (univ \ (S ∩ closure A)) ∧ e - e' ∈ V (interior A)
  | 0,e,he => ⟨0,map_zero _,zero_mem _,by
      rw [sub_zero]; exact V_mono ((interior_subset.trans subset_closure).trans hA) he⟩
  | p+1,e,he => by
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 he
    refine ⟨δ (cut A b),δδ _,V_δ fun x hx => ?_,?_⟩
    · by_cases h: x ∈ closure A
      · exact V_cut A hb x ⟨hA h,fun hS => hx.2 ⟨hS,h⟩⟩
      · exact V_cut_compl A b x h
    · have h1: δ (cut Aᶜ b) ∈ V (interior A):=V_δ (V_mono
        (by rw [closure_compl,compl_compl]) (V_cut_compl Aᶜ b))
      have h2:=(V _).add_mem (V_mono ((interior_subset.trans subset_closure).trans hA) hb') h1
      convert h2 using 1
      have h3:=congrArg δ (cut_compl A b)
      rw [map_add] at h3
      rw [← h3]; abel
lemma V_one {O: Set X} (hO: IsOpen O) {c: Cochain X p} (h: ∀ s,(∀ t,s t ∈ O) → c s = 0):
    c ∈ V O:=fun _ hx => ⟨O,hO,hx,fun s _ => h s⟩
lemma cut_one {A: Set X} {s: Simplex X p} (h: s (vtx 0) ∈ A) (c: Cochain X p):
    cut A c s = c s:=by rw [cut_apply,indicator_of_mem h]; simp
lemma cut_zero {A: Set X} {s: Simplex X p} (h: s (vtx 0) ∉ A) (c: Cochain X p):
    cut A c s = 0:=by rw [cut_apply,indicator_of_notMem h,zero_mul]
abbrev up: Set (Y × ℝ):={y | 0 < y.2}
noncomputable abbrev θ: Cochain (Y × ℝ) 1:=δ (chi up)
lemma cut_up (c: Cochain (Y × ℝ) p) {a: ℝ} (ha: 0 ≤ a):
    cut up c ∈ V (univ ×ˢ Iio (-a)) ∧ c - cut up c ∈ V (univ ×ˢ Ioi a):=
  ⟨V_one (isOpen_univ.prod isOpen_Iio) fun s hs => cut_zero (A:=up) (fun h => by
      have h1: 0 < (s (vtx 0)).2:=h
      have h2: (s (vtx 0)).2 < -a:=(hs (vtx 0)).2
      linarith) c,
    V_one (isOpen_univ.prod isOpen_Ioi) fun s hs => by
      rw [Pi.sub_apply,cut_one (A:=up) (ha.trans_lt (hs _).2),sub_self]⟩
theorem thom_surj {K: Set Y} (hK: IsClosed K) {a: ℝ} (ha: 0 ≤ a): ∀ {p: ℕ}
    {z: Cochain (Y × ℝ) p},z ∈ Cy univ (K ×ˢ Icc (-a) a) p → match p,z with
      | 0,z => z ∈ V univ
      | k+1,z => ∃ v ∈ Cy univ K k,∃ a' ≥ 0,
          z - cu (k+1) θ (pull Prod.fst v) ∈ Ex univ (K ×ˢ Icc (-a') a') (k+1):=by
  intro p z hz
  have hz1: z ∈ Cy univ (K ×ˢ univ) p:=⟨V_sub hz.1 fun x hx => ⟨trivial,fun h =>
    hx.2 ⟨h.1,trivial⟩⟩,hz.2⟩
  have hi: ∀ t: ℝ,Continuous fun y: Y => (y,t):=fun t => by fun_prop
  have hsl: ∀ {q} {c: Cochain (Y × ℝ) q} {O: Set (Y × ℝ)} (t: ℝ),c ∈ V O → (∀ y,(y,t) ∈ O) →
      pull (fun y => (y,t)) c ∈ V univ:=fun t hc hO =>
    V_sub (V_pull hc isOpen_univ (hi t).continuousOn) fun y _ => ⟨trivial,hO y⟩
  have hpr: ∀ {q} {c: Cochain Y q} {O: Set Y},c ∈ V O →
      pull Prod.fst c ∈ V (O ×ˢ (univ: Set ℝ)):=fun hc =>
    V_sub (V_pull hc isOpen_univ continuous_fst.continuousOn) fun y hy => ⟨trivial,hy.1⟩
  have h0: pull (fun y => (y,-a - 1)) z ∈ V univ:=hsl _ hz.1 fun y => ⟨trivial,fun h => by
    have:=h.2.1; simp only at this; linarith⟩
  have h1:=slice hK hz1 (-a - 1)
  have h2: z ∈ Ex univ (K ×ˢ univ) p:=by
    have:=(Ex univ (K ×ˢ univ) p).add_mem h1 (V_le_Ex _ _ _
      (V_sub (hpr h0) fun y _ => ⟨trivial,trivial⟩))
    convert this using 1
    change z = z - pull (fun y => (y.1,-a - 1)) z + pull (fun y => (y.1,-a - 1)) z
    abel
  cases p with
  | zero => exact h2
  | succ k =>
    obtain ⟨e,he,he'⟩:=mem_Ex.1 h2
    let u:=pull (fun y => (y,-a - 1)) e
    have hu: u ∈ Cy univ K k:=⟨V_sub (V_pull he isOpen_univ (hi _).continuousOn)
      fun y hy => ⟨trivial,trivial,fun h => hy.2 h.1⟩,by
        have:=(V univ).sub_mem h0 (hsl (-a - 1) he' fun y => trivial)
        rw [map_sub,sub_sub_cancel] at this; exact this⟩
    let e₁:=e - pull Prod.fst u
    have h3: z - δ e₁ ∈ V univ:=by
      have:=(V univ).add_mem he' (V_sub (hpr hu.2) fun y _ => ⟨trivial,trivial⟩)
      convert this using 1
      simp only [e₁,map_sub]
      change _ = _ + δ (pull Prod.fst u); abel
    have h4: e₁ ∈ V (univ \ (K ×ˢ univ)):=sub_mem he
      (V_sub (hpr hu.1) fun y hy => ⟨⟨trivial,fun h => hy.2 ⟨h,trivial⟩⟩,trivial⟩)
    have h5: ∀ {O: Set (Y × ℝ)},z ∈ V O → δ e₁ ∈ V O:=fun hO => by
      have:=sub_mem hO (V_mono (subset_univ _) h3)
      rwa [sub_sub_cancel] at this
    have hO: ∀ {I: Set ℝ},(∀ t ∈ I,t ∉ Icc (-a) a) → e₁ ∈ Cy (univ ×ˢ I) (K ×ˢ univ) k:=
      fun hI => ⟨V_sub h4 fun x hx => ⟨trivial,hx.2⟩,
        h5 (V_sub hz.1 fun x hx => ⟨trivial,fun h => hI _ hx.2 h.2⟩)⟩
    have h6:=slice_lt hK (a:=-a) (t:=-a - 1) (by linarith)
      (hO fun t ht h => absurd h.1 (not_le.2 ht))
    have h7: pull (fun y: Y × ℝ => (y.1,-a - 1)) e₁ = 0:=by
      funext s
      exact sub_self (e fun t => ((s t).1,-a - 1))
    rw [h7,sub_zero] at h6
    let v:=pull (fun y => (y,a+1)) e₁
    have hv: v ∈ Cy univ K k:=⟨V_sub (V_pull h4 isOpen_univ (hi _).continuousOn)
      fun y hy => ⟨trivial,trivial,fun h => hy.2 h.1⟩,hsl (c:=δ e₁) (a+1)
        (h5 hz.1) fun y => ⟨trivial,fun h => by have:=h.2.2; simp only at this; linarith⟩⟩
    have h8:=slice_gt hK (a:=a) (t:=a+1) (by linarith)
      (hO fun t ht h => absurd h.2 (not_le.2 ht))
    obtain ⟨f,hf1,hf2,hf3⟩:=extend (A:=univ ×ˢ Iic (-a - 1)) (by
      rw [(isClosed_univ.prod isClosed_Iic).closure_eq]
      exact prod_mono_right fun t ht => by rw [mem_Iio]; have: t ≤ _:=ht; linarith) h6
    obtain ⟨g,hg1,hg2,hg3⟩:=extend (A:=univ ×ˢ Ici (a+1)) (by
      rw [(isClosed_univ.prod isClosed_Ici).closure_eq]
      exact prod_mono_right fun t ht => by rw [mem_Ioi]; have: _ ≤ t:=ht; linarith) h8
    rw [(isClosed_univ.prod isClosed_Iic).closure_eq] at hf2
    rw [(isClosed_univ.prod isClosed_Ici).closure_eq] at hg2
    rw [interior_prod_eq,interior_univ,interior_Iic] at hf3
    rw [interior_prod_eq,interior_univ,interior_Ici] at hg3
    let P:=pull (Prod.fst: Y × ℝ → Y) v
    have hP: P ∈ V (Kᶜ ×ˢ (univ: Set ℝ)):=
      V_sub (hpr hv.1) fun y hy => ⟨⟨trivial,hy.1⟩,trivial⟩
    have hc:=cut_up P (a:=a+1) (by linarith)
    refine ⟨v,hv,a+1,by linarith,mem_Ex.2 ⟨e₁ - cut up P - f - g,fun x hx => ?_,?_⟩⟩
    · by_cases hxK: x.1 ∈ K
      · rcases not_and_or.1 fun h: -(a+1) ≤ x.2 ∧ x.2 ≤ a+1 => hx.2 ⟨hxK,h⟩ with h | h
        · have h: x.2 < -a - 1:=by linarith [not_le.1 h]
          have h9:=sub_mem (sub_mem hf3 (V_sub hc.1 fun y hy => ⟨trivial,by
            have: y.2 < _:=hy.2; rw [mem_Iio]; linarith⟩)) (V_sub hg2 fun y hy => ⟨trivial,fun h => by
              have h1: a+1 ≤ y.2:=h.2.2; have h2: y.2 < -a - 1:=hy.2; linarith⟩)
          convert h9 x ⟨trivial,h⟩ using 1
          abel
        · have h: a+1 < x.2:=not_le.1 h
          have h9:=sub_mem (add_mem hg3 hc.2) (V_sub hf2 fun y hy => ⟨trivial,fun h => by
              have h1: y.2 ≤ -a - 1:=h.2.2; have h2: a+1 < y.2:=hy.2; linarith⟩)
          convert h9 x ⟨trivial,h⟩ using 1
          change _ = e₁ - P - g + (P - cut up P) - f
          abel
      · have h10: ∀ {q: ℕ} {S: Set ℝ} {c: Cochain (Y × ℝ) q},
            c ∈ V (univ \ (K ×ˢ univ ∩ univ ×ˢ S)) → c ∈ V {x}:=fun hc =>
          V_pt.2 (hc x ⟨trivial,fun h => hxK h.1.1⟩)
        exact V_pt.1 (sub_mem (sub_mem (sub_mem (V_pt.2 (h4 x ⟨trivial,fun h => hxK h.1⟩))
          (V_cut _ (V_pt.2 (hP x ⟨hxK,trivial⟩)))) (h10 hf2)) (h10 hg2))
    · have h11: δ P ∈ V univ:=V_sub (hpr hv.2) fun y _ => ⟨trivial,trivial⟩
      have:=add_mem h3 (V_cut up h11)
      convert this using 1
      simp only [map_sub,δ_cut,hf1,hg1,sub_zero,e₁,P]
      abel
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y: Type} {p q m n k: ℕ}
def one: Cochain X 0:=fun _ => 1
lemma cu_one (c: Cochain X p): cu p one c = c:=by
  funext s; simp only [cu_apply,one,one_mul,zero_add,ps_id]
lemma one_cu (c: Cochain X p): cu p c one = c:=by
  funext s; simp only [cu_apply,one,mul_one,ps_id]
lemma δ_const (γ: ℝ): δ (fun _ => γ: Cochain X p) = fun _ => if Even p then 0 else γ:=by
  funext s
  rw [δ_apply,← Finset.sum_mul,Fin.sum_neg_one_pow]
  by_cases h: Even p <;> simp [h,parity_simps]
lemma δ_one: δ (one: Cochain X 0) = 0:=
  (δ_const 1).trans (funext fun _ => if_pos (by simp))
noncomputable def ω: ∀ n,(Fin n → Cochain X 0) → Cochain X n
  | 0,_ => one
  | n+1,a => cu (n+1) (δ (a 0)) (ω n fun i => a i.succ)
lemma δ_ω: ∀ (n: ℕ) (a: Fin n → Cochain X 0),δ (ω n a) = 0
  | 0,_ => δ_one
  | n+1,a => by rw [ω,δ_cu (by omega),δδ,δ_ω n]; simp
lemma pull_ω (g: Y → X): ∀ (n: ℕ) (a: Fin n → Cochain X 0),
    pull g (ω n a) = ω n fun i => pull g (a i)
  | 0,_ => rfl
  | n+1,a => by rw [ω,pull_cu,pull_ω g n,ω,δ_pull]
variable [TopologicalSpace X] [TopologicalSpace Y]
lemma V_ω {O: Set X}: ∀ {n: ℕ} {a: Fin n → Cochain X 0} (j: Fin n),δ (a j) ∈ V O → ω n a ∈ V O
  | 0,_,j,_ => j.elim0
  | n+1,a,j,h => by
    rw [ω]
    refine Fin.cases (fun h => V_cul h _) (fun j h => V_cur _ (V_ω (a:=fun i => a i.succ) j h)) j h
lemma Ex_sub {O O' S: Set X} (h: O' ⊆ O): ∀ p,Ex O S p ≤ Ex O' S p
  | 0 => V_mono h
  | _ + 1 => sup_le_sup (V_mono h) (Submodule.map_mono (V_mono fun _ hx => ⟨h hx.1,hx.2⟩))
lemma cu_Ex_l {O O' S S': Set X} (hm: m = p + q) {e: Cochain X p} (he: e ∈ Ex O S' p)
    {z: Cochain X q} (hz: δ z ∈ V O') (h: ∀ x ∈ O',Van z x ∨ x ∈ O ∧ (x ∉ S → x ∉ S')):
    cu m e z ∈ Ex O' S m:=by
  have key: ∀ {l} {c: Cochain X p},c ∈ V O → cu l c z ∈ V O':=fun hc x hx =>
    V_pt.1 ((h x hx).elim (fun h => V_cur _ (V_pt.2 h)) fun h => V_cul (V_pt.2 (hc x h.1)) _)
  cases p with
  | zero => exact V_le_Ex _ _ _ (key he)
  | succ p =>
    obtain ⟨m,rfl⟩: ∃ l,m = l+1:=⟨p + q,by omega⟩
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 he
    refine mem_Ex.2 ⟨cu m b z,fun x hx => V_pt.1 ((h x hx.1).elim (fun h => V_cur _ (V_pt.2 h))
      fun h => V_cul (V_pt.2 (hb x ⟨h.1,h.2 hx.2⟩)) _),?_⟩
    have:=sub_mem (key (l:=m+1) hb') (Submodule.smul_mem _ ((-1: ℝ) ^ p)
      (V_cur (n:=m+1) b hz))
    convert this using 1
    rw [δ_cu (by omega),map_sub,LinearMap.sub_apply]; abel
lemma cu_Ex_r {O O' S S': Set X} (hm: m = p + q) {e: Cochain X q} (he: e ∈ Ex O S' q)
    {z: Cochain X p} (hz: δ z ∈ V O') (h: ∀ x ∈ O',Van z x ∨ x ∈ O ∧ (x ∉ S → x ∉ S')):
    cu m z e ∈ Ex O' S m:=by
  have key: ∀ {l} {c: Cochain X q},c ∈ V O → cu l z c ∈ V O':=fun hc x hx =>
    V_pt.1 ((h x hx).elim (fun h => V_cul (V_pt.2 h) _) fun h => V_cur _ (V_pt.2 (hc x h.1)))
  cases q with
  | zero => exact V_le_Ex _ _ _ (key he)
  | succ q =>
    obtain ⟨m,rfl⟩: ∃ l,m = l+1:=⟨p + q,by omega⟩
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 he
    refine mem_Ex.2 ⟨(-1: ℝ) ^ p • cu m z b,Submodule.smul_mem _ _ fun x hx =>
      V_pt.1 ((h x hx.1).elim (fun h => V_cul (V_pt.2 h) _)
      fun h => V_cur _ (V_pt.2 (hb x ⟨h.1,h.2 hx.2⟩))),?_⟩
    have:=sub_mem (key (l:=m+1) hb') (Submodule.smul_mem _ ((-1: ℝ) ^ p)
      (V_cul (n:=m+1) hz b))
    convert this using 1
    have h2: ((-1: ℝ) ^ p) * (-1) ^ p = 1:=by rw [← mul_pow]; simp
    rw [map_smul,δ_cu (by omega),map_sub,smul_add,smul_smul,h2,one_smul]; abel
lemma ω_diff {O: Set X}: ∀ (n: ℕ) (a a': Fin n → Cochain X 0) (r κ: Fin n → ℝ) {S: Set X},
    (∀ x ∈ O,x ∉ S → ∀ i,Van (a i - r i • a' i - κ i • one) x ∨
      ∃ j ≠ i,Van (δ (a j)) x ∧ Van (δ (a' j)) x) → ω n a - (∏ i,r i) • ω n a' ∈ Ex O S n
  | 0,a,a',r,κ,S,h => by simp [ω]
  | n+1,a,a',r,κ,S,h => by
    have h1:=ω_diff n (fun i => a i.succ) (fun i => a' i.succ) (fun i => r i.succ)
      (fun i => κ i.succ) (S:=S ∪ {x | Van (δ (a 0)) x}) fun x hx hS i => by
        refine (h x hx (fun h => hS (Or.inl h)) i.succ).imp id ?_
        rintro ⟨j,hj,h1,h2⟩
        obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.2 (show j ≠ 0 by
          rintro rfl; exact hS (Or.inr h1))
        exact ⟨j,fun h => hj (h ▸ rfl),h1,h2⟩
    have h2:=cu_Ex_r (m:=n+1) (z:=δ (a 0)) (S:=S) (O':=O) (by omega) h1 (by simp)
      fun x hx => or_iff_not_imp_left.2 fun h => ⟨hx,fun hS hS' => hS'.elim hS h⟩
    have h3: cu (n+1) (δ (a 0) - r 0 • δ (a' 0)) (ω n fun i => a' i.succ) ∈ Ex O S (n+1):=by
      refine mem_Ex.2 ⟨cu n (a 0 - r 0 • a' 0 - κ 0 • one) (ω n fun i => a' i.succ),fun x hx => ?_,?_⟩
      · refine V_pt.1 ((h x hx.1 hx.2 0).elim (fun h => V_cul (V_pt.2 h) _) ?_)
        rintro ⟨j,hj,-,h2⟩
        obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.2 hj
        exact V_cur _ (V_ω (a:=fun i => a' i.succ) j (V_pt.2 h2))
      · rw [δ_cu (by omega),δ_ω]
        simp [δ_one]
    have h4:=add_mem h2 (Submodule.smul_mem _ (∏ i: Fin n,r i.succ) h3)
    convert h4 using 1
    rw [ω,ω,Fin.prod_univ_succ,map_sub,map_sub,map_smul,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_sub,smul_smul,mul_comm (r 0)]
    abel
abbrev po (f: X → ℝ): Set X:={x | 0 < f x}
lemma chi_pos {f: X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N) {x: X} (hx: x ∈ N)
    (h: 0 < f x): Van (chi (po f) - one) x:=
  ⟨N ∩ f ⁻¹' Ioi 0,hf.isOpen_inter_preimage hN isOpen_Ioi,⟨hx,h⟩,fun s _ hs => by
    rw [Pi.sub_apply,chi,cut_one (A:=po f) (hs _).2]; exact sub_self _⟩
lemma chi_neg {f: X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N) {x: X} (hx: x ∈ N)
    (h: f x < 0): Van (chi (po f)) x:=
  ⟨N ∩ f ⁻¹' Iio 0,hf.isOpen_inter_preimage hN isOpen_Iio,⟨hx,h⟩,fun s _ hs =>
    cut_zero (A:=po f) (fun h => by
      have h1: 0 < f (s (vtx 0)):=h
      have h2: f (s (vtx 0)) < 0:=(hs (vtx 0)).2
      linarith) _⟩
lemma chi_ne {f: X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N) {x: X} (hx: x ∈ N)
    (h: f x ≠ 0): Van (δ (chi (po f))) x:=by
  rcases lt_or_gt_of_ne h with h | h
  · exact V_pt.1 (V_δ (V_pt.2 (chi_neg hN hf hx h)))
  · have:=V_δ (V_pt.2 (chi_pos hN hf hx h))
    rw [map_sub,δ_one,sub_zero] at this
    exact V_pt.1 this
noncomputable abbrev Ω (f: X → E n): Cochain X n:=ω n fun i => chi (po fun x => f x i)
lemma pull_Ω (g: Y → X) (f: X → E n): pull g (Ω f) = Ω fun y => f (g y):=by
  rw [Ω,pull_ω]; rfl
lemma V_Ω {f: X → E n} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N):
    Ω f ∈ V (N \ {x | f x = 0}):=fun x hx => by
  obtain ⟨j,hj⟩:=Function.ne_iff.1 hx.2
  exact V_pt.1 (V_ω j (V_pt.2 (chi_ne hN ((continuous_apply j).comp_continuousOn hf) hx.1 hj)))
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X]
lemma const_Ex (x₀: X) (γ: ℝ) (h: (fun _ => γ: Cochain X (k+1)) ∈ Cy univ univ (k+1)):
    (fun _ => γ: Cochain X (k+1)) ∈ Ex univ univ (k+1):=by
  by_cases hk: Even k
  · have h1: δ (fun _ => γ: Cochain X (k+1)) = fun _ => γ:=by
      rw [δ_const]; simp [hk,parity_simps]
    have h2:=h.2
    change δ _ ∈ V univ at h2
    rw [h1] at h2
    obtain ⟨U,_,hU,h3⟩:=h2 x₀ trivial
    have h4: γ = 0:=h3 (fun _ => x₀) continuous_const fun _ => hU
    rw [h4]; exact zero_mem _
  · refine mem_Ex.2 ⟨fun _ => γ,fun x hx => absurd trivial hx.2,?_⟩
    rw [δ_const,if_neg hk,sub_self]; exact zero_mem _
lemma contr {c: Cochain (E n) p} (hc: c ∈ Cy univ univ p):
    c - (fun _ => c fun _ => 0) ∈ Ex univ univ p:=by
  have:=hom_map (F:=fun y: E n × ℝ => y.2 • y.1) (S:=univ) (K:=univ) (by fun_prop)
    isClosed_univ (fun _ _ _ => trivial) hc 0 1
  simp only [one_smul,zero_smul] at this
  exact this
lemma contr_pos {c: Cochain (E n) (k+1)} (hc: c ∈ Cy univ univ (k+1)):
    c ∈ Ex univ univ (k+1):=by
  have h1:=contr hc
  have h2:=const_Ex (0: E n) (c fun _ => 0) (by
    have:=sub_mem hc (Ex_le_Cy _ _ _ h1)
    rwa [sub_sub_cancel] at this)
  have:=add_mem h1 h2
  rwa [sub_add_cancel] at this
end
def bx (n: ℕ) (a: ℝ): Set (E n):={x | ∀ i,x i ∈ Icc (-a) a}
lemma bx_closed (n: ℕ) (a: ℝ): IsClosed (bx n a):=by
  simp only [bx,setOf_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
lemma bx_mono {a b: ℝ} (h: a ≤ b): bx n a ⊆ bx n b:=fun _ hx i =>
  ⟨by linarith [(hx i).1],(hx i).2.trans h⟩
lemma bx_zero {a: ℝ}: bx 0 a = univ:=eq_univ_of_forall fun _ i => i.elim0
noncomputable def ωq (n q: ℕ): Cochain (E n) q:=
  if h: n = q then h ▸ Ω (fun x: E n => x) else 0
lemma ωq_self (n: ℕ): ωq n n = Ω (fun x: E n => x):=by simp [ωq]
abbrev glu (y: E n × ℝ): E (n+1):=Fin.cons y.2 y.1
abbrev spl (x: E (n+1)): E n × ℝ:=(Fin.tail x,x 0)
lemma pull_glu: pull glu (Ω fun x: E (n+1) => x) =
    cu (n+1) θ (pull Prod.fst (Ω fun x: E n => x)):=by
  rw [Ω,pull_ω,pull_Ω]; rfl
lemma pull_ωq: pull glu (ωq (n+1) (k+1)) = cu (k+1) θ (pull Prod.fst (ωq n k)):=by
  by_cases h: n = k
  · subst h; rw [ωq_self,ωq_self,pull_glu]
  · simp [ωq,h]
lemma cont_glu: Continuous (glu: E n × ℝ → E (n+1)):=
  continuous_pi fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [glu] using continuous_snd
    · change Continuous fun y: E n × ℝ => y.1 i; fun_prop
lemma cont_spl: Continuous (spl: E (n+1) → E n × ℝ):=
  (continuous_pi fun i => continuous_apply _).prodMk (continuous_apply 0)
lemma glu_spl (x: E (n+1)): glu (spl x) = x:=Fin.cons_self_tail x
lemma glu_bx {a: ℝ} {y: E n × ℝ}: glu y ∈ bx (n+1) a ↔ y ∈ bx n a ×ˢ Icc (-a) a:=by
  constructor
  · exact fun h => ⟨fun i => by simpa [glu] using h i.succ,by simpa [glu] using h 0⟩
  · intro h i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [glu] using h.2
    · simpa [glu] using h.1 i
lemma θ_off {x: Y × ℝ} [TopologicalSpace Y] (h: x.2 ≠ 0): Van θ x:=
  chi_ne (f:=Prod.snd) isOpen_univ continuous_snd.continuousOn trivial h
theorem box: ∀ (n q: ℕ) (a: ℝ),0 ≤ a → ∀ z: Cochain (E n) q,z ∈ Cy univ (bx n a) q →
    ∃ a' ≥ 0,∃ r: ℝ,z - r • ωq n q ∈ Ex univ (bx n a') q:=by
  intro n
  induction n with
  | zero =>
    intro q a _ z hz
    rw [bx_zero] at hz
    refine ⟨0,le_rfl,z fun _ => 0,?_⟩
    rw [bx_zero]
    cases q with
    | zero =>
      have: (z fun _ => 0) • ωq 0 0 = fun _ => z fun _ => 0:=by
        rw [ωq_self]; funext s; simp [ω,one]
      rw [this]; exact contr hz
    | succ q => simpa [ωq] using contr_pos hz
  | succ n ih =>
    intro q a ha z hz
    have h1: pull glu z ∈ Cy univ (bx n a ×ˢ Icc (-a) a) q:=
      Cy_pull (O:=univ) (S:=bx (n+1) a) isOpen_univ cont_glu.continuousOn (fun _ _ => trivial)
        (fun y hy => glu_bx.1 hy.2) hz
    have h2:=thom_surj (bx_closed n a) ha h1
    have h3: pull spl (pull glu z) = z:=by
      funext s; change z _ = _; congr 1; funext t; exact glu_spl _
    have back: ∀ {a': ℝ} {c: Cochain (E n × ℝ) q},c ∈ Ex univ (bx n a' ×ˢ Icc (-a') a') q →
        pull spl c ∈ Ex univ (bx (n+1) a') q:=fun {a' c} hc =>
      Ex_pull (O:=univ) (S:=bx n a' ×ˢ Icc (-a') a') isOpen_univ cont_spl.continuousOn
        (fun _ _ => trivial) (fun x hx => by rw [← glu_spl x]; exact glu_bx.2 hx.2) hc
    cases q with
    | zero =>
      refine ⟨a,ha,0,?_⟩
      rw [zero_smul,sub_zero,← h3]
      exact back h2
    | succ k =>
      obtain ⟨v,hv,a₁,ha₁,h4⟩:=h2
      obtain ⟨a₂,ha₂,r,h5⟩:=ih k a ha v hv
      refine ⟨max a₁ (max a a₂),le_max_of_le_left ha₁,r,?_⟩
      have hA: a₁ ≤ max a₁ (max a a₂):=le_max_left _ _
      have hB: a₂ ≤ max a₁ (max a a₂):=(le_max_right _ _).trans (le_max_right _ _)
      have hC: a ≤ max a₁ (max a a₂):=(le_max_left _ _).trans (le_max_right _ _)
      have h6:=Ex_pull (g:=(Prod.fst: E n × ℝ → E n)) (O':=univ) (S':=bx n a₂ ×ˢ univ)
        (O:=univ) (S:=bx n a₂) isOpen_univ continuous_fst.continuousOn (fun _ _ => trivial)
        (fun x hx => ⟨hx.2,trivial⟩) h5
      have h7:=cu_Ex_r (m:=k+1) (z:=(θ: Cochain (E n × ℝ) 1)) (O':=univ)
        (S:=bx n a₂ ×ˢ Icc (-a₂) a₂) (by omega) h6 (by simp) fun x _ => by
          by_cases hx: x.2 = 0
          · exact Or.inr ⟨trivial,fun h h' => h ⟨h'.1,by rw [hx]; exact ⟨by linarith,ha₂⟩⟩⟩
          · exact Or.inl (θ_off hx)
      have h8: ∀ {b c: ℝ},b ≤ c → bx n a ×ˢ Icc (-b) b ⊆ bx n a ×ˢ Icc (-c) c:=fun h =>
        prod_mono_right (Icc_subset_Icc (by linarith) h)
      have h9:=add_mem (Ex_mono (S':=bx n (max a₁ (max a a₂)) ×ˢ
          Icc (-(max a₁ (max a a₂))) (max a₁ (max a a₂)))
          (fun x hx => ⟨bx_mono hC hx.2.1,(h8 hA hx.2).2⟩) _ h4)
        (Ex_mono (S':=bx n (max a₁ (max a a₂)) ×ˢ
          Icc (-(max a₁ (max a a₂))) (max a₁ (max a a₂))) (fun x hx => ⟨bx_mono hB hx.2.1,Icc_subset_Icc (by linarith) hB hx.2.2⟩) _ h7)
      have h10:=back h9
      convert h10 using 1
      rw [map_sub,map_smul,map_sub,map_smul,← pull_ωq,sub_add_sub_cancel,map_sub,map_smul,h3]
      congr 2
      funext s; symm; change ωq _ _ _ = _; congr 1; funext t; exact glu_spl _
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X]
lemma V_cut_int (A: Set X) (c: Cochain X p): cut Aᶜ c ∈ V (interior A):=
  V_sub (V_cut_compl Aᶜ c) fun x hx => by rwa [closure_compl,compl_compl]
lemma glob {O S A: Set X} (hS: S ⊆ interior A) (hA: closure A ⊆ O) {z: Cochain X q}
    (hz: z ∈ V (univ \ O)) (h: z ∈ Ex O S q): z ∈ Ex univ S q:=by
  have hu: ∀ {c: Cochain X q},c ∈ V O → c ∈ V (univ \ O) → c ∈ V univ:=fun h h' =>
    V_sub (V_union h h') fun x _ => by by_cases hx: x ∈ O <;> simp [hx]
  cases q with
  | zero => exact hu h hz
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 h
    have h1: cut A b ∈ V (univ \ S):=fun x hx => by
      by_cases h: x ∈ closure A
      · exact V_cut A hb x ⟨hA h,hx.2⟩
      · exact V_cut_compl A b x h
    have h2: cut Aᶜ b ∈ V O:=fun x hx => by
      by_cases h: x ∈ S
      · exact V_cut_int A b x (hS h)
      · exact V_cut _ hb x ⟨hx,h⟩
    refine mem_Ex.2 ⟨cut A b,h1,hu ?_ (sub_mem hz (V_δ (V_sub h1 fun x hx =>
      ⟨trivial,fun h => hx.2 (hA (subset_closure (interior_subset (hS h))))⟩)))⟩
    have:=add_mem hb' (V_δ h2)
    convert this using 1
    have h3:=congrArg δ (cut_compl A b)
    rw [map_add] at h3; rw [← h3]; abel
structure Cell (O: Set X) (φ: X → E n) (ψ: E n → X): Prop where
  op: IsOpen O
  cφ: ContinuousOn φ O
  cψ: Continuous ψ
  mem: ∀ y,ψ y ∈ O
  l: ∀ y,φ (ψ y) = y
  r: ∀ x ∈ O,ψ (φ x) = x
variable {O: Set X} {φ: X → E n} {ψ: E n → X}
lemma Cell.pp (h: Cell O φ ψ) (w: Cochain X q): w - pull φ (pull ψ w) ∈ V O:=
  V_one h.op fun s hs => by
    rw [Pi.sub_apply,sub_eq_zero]
    exact congrArg _ (funext fun t => (h.r _ (hs t)).symm)
lemma supp_closed (b: Cochain X q): IsClosed {x | ¬ Van b x}:=by
  obtain ⟨O,hO,h1,h2⟩:=V_open (c:=b)
  have: {x | ¬ Van b x} = Oᶜ:=by ext x; exact not_congr ⟨h2 x,h1 x⟩
  rw [this]; exact hO.isClosed_compl
lemma Cell.supp [CompactSpace X] (h: Cell O φ ψ) {b: Cochain X q} (hb: b ∈ V (univ \ O)):
    ∃ a ≥ 0,pull ψ b ∈ V (univ \ bx n a):=by
  have h1: IsCompact {x | ¬ Van b x}:=(supp_closed b).isCompact
  have h2: {x | ¬ Van b x} ⊆ O:=fun x hx => by by_contra h; exact hx (hb x ⟨trivial,h⟩)
  obtain ⟨C,hC⟩:=(h1.image_of_continuousOn (h.cφ.mono h2)).isBounded.exists_norm_le
  refine ⟨max C 0,le_max_right _ _,V_sub (V_pull (O:={x | Van b x}) (fun x hx => hx) isOpen_univ
    h.cψ.continuousOn) fun y hy => ⟨trivial,?_⟩⟩
  by_contra h3
  have h4:=hC _ ⟨ψ y,h3,rfl⟩
  rw [h.l] at h4
  exact hy.2 fun i => abs_le.1 (((norm_le_pi_norm y i).trans h4).trans (le_max_left _ _))
lemma Cell.push [CompactSpace X] (h: Cell O φ ψ) {z: Cochain X q} (hz: z ∈ Ex univ O q):
    ∃ a ≥ 0,pull ψ z ∈ Ex univ (bx n a) q:=by
  have h1: ∀ {q} {c: Cochain X q},c ∈ V univ → pull ψ c ∈ V univ:=fun hc =>
    V_sub (V_pull hc isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial,trivial⟩
  cases q with
  | zero => exact ⟨0,le_rfl,h1 hz⟩
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hz
    obtain ⟨a,ha,h2⟩:=h.supp hb
    exact ⟨a,ha,mem_Ex.2 ⟨_,h2,h1 hb'⟩⟩
lemma Cell.back [CompactSpace X] [T2Space X] (h: Cell O φ ψ) {w: Cochain X q}
    (hw: w ∈ V (univ \ O)) {a: ℝ} (h1: pull ψ w ∈ Ex univ (bx n a) q): w ∈ Ex univ O q:=by
  have hc: IsCompact (bx n (a+1)):=by
    have: bx n (a+1) = univ.pi fun _ => Icc (-(a+1)) (a+1):=by
      ext x; exact ⟨fun h i _ => h i,fun h i => h i trivial⟩
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have h2: ψ '' bx n (a+1) ⊆ O:=by rintro _ ⟨y,-,rfl⟩; exact h.mem y
  have h3: IsClosed (ψ '' bx n (a+1)):=(hc.image h.cψ).isClosed
  have h4:=Ex_pull (O:=univ) (S:=bx n a) (O':=O) (S':=O ∩ φ ⁻¹' bx n a) h.op h.cφ
    (fun _ _ => trivial) (fun x hx => hx) h1
  have h5:=add_mem (V_le_Ex O (O ∩ φ ⁻¹' bx n a) q (h.pp w)) h4
  rw [sub_add_cancel] at h5
  refine Ex_mono (S:=O ∩ φ ⁻¹' bx n a) (fun x hx => hx.2.1) _
    (glob (A:=ψ '' bx n (a+1)) ?_ (h3.closure_eq.trans_subset h2) hw h5)
  have h6: IsOpen {y: E n | ∀ i,y i ∈ Ioo (-(a+1)) (a+1)}:=by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  refine (interior_maximal ?_ (h.cφ.isOpen_inter_preimage h.op h6)).trans' ?_
  · exact fun x hx => ⟨φ x,fun i => ⟨(hx.2 i).1.le,(hx.2 i).2.le⟩,h.r x hx.1⟩
  · exact fun x hx => ⟨hx.1,fun i => ⟨by linarith [(hx.2 i).1],by linarith [(hx.2 i).2]⟩⟩
end
variable [TopologicalSpace M] [ChartedSpace (E n) M]
def Pt (x: M) (w: Cochain M n): Prop:=w ∈ V (univ \ {x}) ∧ ∃ O',IsOpen O' ∧ x ∈ O' ∧
  w - Ω (fun y => chartAt (E n) x y - chartAt (E n) x x) ∈ Ex O' {x} n
lemma nhd [CompactSpace M] [T2Space M] {O: Set M} (hO: IsOpen O) {x: M} (hx: x ∈ O):
    ∃ A: Set M,{x} ⊆ interior A ∧ closure A ⊆ O:=by
  obtain ⟨A,h1,h2,h3⟩:=exists_mem_nhds_isClosed_subset (hO.mem_nhds hx)
  exact ⟨A,singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 h1),h2.closure_eq.trans_subset h3⟩
lemma Pt.uniq [CompactSpace M] [T2Space M] {x: M} {w w': Cochain M n} (h: Pt x w)
    (h': Pt x w'): w - w' ∈ Ex univ {x} n:=by
  obtain ⟨h1,O,hO,hx,h2⟩:=h
  obtain ⟨h1',O',hO',hx',h2'⟩:=h'
  obtain ⟨A,hA,hA'⟩:=nhd (hO.inter hO') ⟨hx,hx'⟩
  refine glob hA hA' (V_sub (sub_mem h1 h1') fun y hy => ⟨trivial,fun h => hy.2 ?_⟩) ?_
  · rw [mem_singleton_iff.1 h]; exact ⟨hx,hx'⟩
  · have:=sub_mem (Ex_sub inter_subset_left _ h2) (Ex_sub inter_subset_right _ h2')
    rwa [sub_sub_sub_cancel_right] at this
lemma Pt.exists [CompactSpace M] [T2Space M] (x: M): ∃ w: Cochain M n,Pt x w:=by
  obtain ⟨A,hA,hA'⟩:=nhd (chartAt (E n) x).open_source (mem_chart_source _ x)
  let f: M → E n:=fun y => chartAt (E n) x y - chartAt (E n) x x
  have hf: ContinuousOn f (chartAt (E n) x).source:=
    (chartAt (E n) x).continuousOn.sub continuousOn_const
  refine ⟨cut A (Ω f),V_cut' (V_sub (V_Ω (chartAt (E n) x).open_source hf) fun y hy =>
    ⟨hA' hy.2,fun h => hy.1.2 ?_⟩),interior A,isOpen_interior,hA rfl,V_le_Ex _ _ _ ?_⟩
  · exact (chartAt (E n) x).injOn (hA' hy.2) (mem_chart_source _ x) (sub_eq_zero.1 h)
  · have:=neg_mem (V_cut_int A (Ω f))
    convert this using 1
    conv_lhs => rw [← cut_compl A (Ω f)]
    simp only [cut_compl]
    rw [← sub_eq_zero]
    have h1:=cut_compl A (Ω f)
    rw [sub_neg_eq_add,sub_add_eq_add_sub,h1,sub_self]
structure PA (n: ℕ) [ChartedSpace (E n) M] (O: Set M): Prop where
  top: ∀ q,n < q → Cy univ O q ≤ Ex univ O q
  span: Cy univ O n ≤ Ex univ O n ⊔ Submodule.span ℝ {w | ∃ x ∈ O,Pt x w}
  ex: ∃ lam: Cochain M n →ₗ[ℝ] ℝ,(∀ c ∈ Ex univ O n,lam c = 0) ∧
    ∀ x ∈ O,∀ w,Pt x w → lam w = 1
structure OCell (O: Set M) (φ: M → E n) (ψ: E n → M): Prop extends Cell O φ ψ where
  nrm: ∀ x ∈ O,∀ w,Pt x w → ∃ a,pull ψ w - Ω (fun y: E n => y) ∈ Ex univ (bx n a) n
variable [CompactSpace M] [T2Space M]
lemma OCell.span {O: Set M} {φ: M → E n} {ψ: E n → M} (h: OCell O φ ψ) {z: Cochain M n}
    (hz: z ∈ Cy univ O n) {x: M} (hx: x ∈ O) {w: Cochain M n} (hw: Pt x w):
    ∃ r: ℝ,z - r • w ∈ Ex univ O n:=by
  obtain ⟨a,ha,h1⟩:=h.supp hz.1
  obtain ⟨a₁,ha₁,r,h2⟩:=box n n a ha (pull ψ z) ⟨h1,V_sub
    (V_pull (c:=δ z) hz.2 isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial,trivial⟩⟩
  obtain ⟨a₂,h3⟩:=h.nrm x hx w hw
  refine ⟨r,h.back (a:=max a₁ a₂) (sub_mem hz.1 (Submodule.smul_mem _ _ (V_sub hw.1 fun y hy =>
    ⟨trivial,fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx)⟩))) ?_⟩
  have h4:=sub_mem (Ex_mono (S':=bx n (max a₁ a₂)) (fun x hx => bx_mono (le_max_left _ _) hx.2) _ h2)
    (Submodule.smul_mem _ r (Ex_mono (fun x hx => bx_mono (le_max_right _ _) hx.2) _ h3))
  convert h4 using 1
  rw [ωq_self,map_sub,map_smul,smul_sub]; abel
lemma OCell.ne {O: Set M} {φ: M → E n} {ψ: E n → M} (h: OCell O φ ψ) (hq: q ≠ n):
    Cy univ O q ≤ Ex univ O q:=fun z hz => by
  obtain ⟨a,ha,h1⟩:=h.supp hz.1
  obtain ⟨a₁,ha₁,r,h2⟩:=box n q a ha (pull ψ z) ⟨h1,V_sub
    (V_pull (c:=δ z) hz.2 isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial,trivial⟩⟩
  refine h.back (a:=a₁) hz.1 ?_
  simpa [ωq,hq.symm] using h2
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X: Type} {p q m n k: ℕ}
lemma fac {C C': Type*} [AddCommGroup C] [Module ℝ C] [AddCommGroup C'] [Module ℝ C']
    (Z: Submodule ℝ C) (f: C →ₗ[ℝ] C') (ν: C →ₗ[ℝ] ℝ) (U: Submodule ℝ C')
    (h: ∀ z ∈ Z,f z ∈ U → ν z = 0):
    ∃ μ: C' →ₗ[ℝ] ℝ,(∀ u ∈ U,μ u = 0) ∧ ∀ z ∈ Z,μ (f z) = ν z:=by
  let g: Z →ₗ[ℝ] C' ⧸ U:=U.mkQ ∘ₗ f ∘ₗ Z.subtype
  obtain ⟨s,hs⟩:=g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨t,ht⟩:=(ν ∘ₗ Z.subtype ∘ₗ s).exists_extend
  refine ⟨t ∘ₗ U.mkQ,fun u hu => by simp [(Submodule.Quotient.mk_eq_zero U).2 hu],fun z hz => ?_⟩
  have h1: t (g ⟨z,hz⟩) = ν (s (g.rangeRestrict ⟨z,hz⟩)):=
    LinearMap.congr_fun ht (g.rangeRestrict ⟨z,hz⟩)
  have h2: g (s (g.rangeRestrict ⟨z,hz⟩)) = g ⟨z,hz⟩:=
    congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict ⟨z,hz⟩))
  have h3:=h _ (sub_mem (s (g.rangeRestrict ⟨z,hz⟩)).2 hz) ((Submodule.Quotient.mk_eq_zero U).1 (by
    have:=sub_eq_zero.2 h2
    rw [← map_sub] at this; exact this))
  rw [map_sub,sub_eq_zero] at h3
  exact h1.trans h3
variable [TopologicalSpace X]
lemma part [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {O₁ O₂: Set X} (h₁: IsOpen O₁)
    (h₂: IsOpen O₂): ∃ A: Set X,(O₁ ∪ O₂) ∩ closure A ⊆ O₁ ∧ (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂:=by
  letI:=TopologicalSpace.metrizableSpaceMetric X
  have key: ∀ {O₁ O₂: Set X},IsOpen O₂ → (O₁ ∪ O₂) ∩
      {x | Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ} ⊆ O₁:=by
    rintro O₁ O₂ h₂ x ⟨hx,h⟩
    by_contra h1
    have h3: Metric.infEDist x O₂ᶜ = 0:=le_antisymm
      (h.trans (Metric.infEDist_zero_of_mem h1).le) bot_le
    exact (Metric.mem_iff_infEDist_zero_of_closed h₂.isClosed_compl).2 h3 (hx.resolve_left h1)
  refine ⟨{x | Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ},?_,?_⟩
  · rw [(isClosed_le Metric.continuous_infEDist Metric.continuous_infEDist).closure_eq]
    exact key h₂
  · refine Subset.trans (inter_subset_inter_right _ (closure_minimal (fun x hx => ?_)
      (isClosed_le Metric.continuous_infEDist Metric.continuous_infEDist))) (union_comm O₂ O₁ ▸ key h₁)
    exact (not_le.1 (show ¬ Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ from hx)).le
variable {A O O₁ O₂: Set X}
lemma V_off (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) {z: Cochain X q} (hz: z ∈ V (univ \ (O₁ ∪ O₂))):
    cut A z ∈ V (univ \ O₁):=
  V_cut' (V_sub hz fun _ hx => ⟨trivial,fun h' => hx.1.2 (h ⟨h',hx.2⟩)⟩)
lemma Cy_open {c: Cochain X p}: c ∈ Cy O univ p ↔ δ c ∈ V O:=
  ⟨fun h => h.2,fun h => ⟨fun _ hx => absurd trivial hx.2,h⟩⟩
lemma V_nil {c: Cochain X p}: c ∈ V (O \ univ):=fun _ hx => absurd trivial hx.2
lemma V_cap {c: Cochain X p} (h1: c ∈ V (univ \ O₁)) (h2: c ∈ V (univ \ O₂)):
    c ∈ V (univ \ (O₁ ∩ O₂)):=
  V_sub (V_union h1 h2) fun x hx => by
    by_cases h: x ∈ O₁
    exacts [Or.inr ⟨trivial,fun h' => hx.2 ⟨h,h'⟩⟩,Or.inl ⟨trivial,h⟩]
lemma V_sup {c: Cochain X p} (h1: c ∈ V O) (h2: c ∈ V (univ \ O)): c ∈ V univ:=
  V_sub (V_union h1 h2) fun x _ => by by_cases h: x ∈ O <;> simp [h]
lemma Ex_open {c: Cochain X (p+1)}: c ∈ Ex O univ (p+1) ↔ ∃ b,c - δ b ∈ V O:=
  mem_Ex.trans ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩,fun ⟨b,h⟩ => ⟨b,V_nil,h⟩⟩
lemma Ex_cy {c: Cochain X p} (h: c ∈ Ex O univ p): δ c ∈ V O:=(Ex_le_Cy _ _ _ h).2
lemma split (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂) {z: Cochain X q}
    (hz: z ∈ Cy univ (O₁ ∪ O₂) q): δ (cut A z) ∈ Cy univ (O₁ ∩ O₂) (q+1) ∧
    (δ (cut A z) ∈ Ex univ (O₁ ∩ O₂) (q+1) →
      ∃ z₁ ∈ Cy univ O₁ q,∃ z₂ ∈ Cy univ O₂ q,z = z₁ + z₂):=by
  have h1:=V_off h hz.1
  have h2: cut Aᶜ z ∈ V (univ \ O₂):=V_off (by rwa [union_comm]) (by rw [union_comm]; exact hz.1)
  have h3: δ (cut A z) = δ z - δ (cut Aᶜ z):=by
    rw [← map_sub]; congr 1; exact eq_sub_of_add_eq (cut_compl A z)
  have hz2: δ z ∈ V univ:=hz.2
  refine ⟨⟨V_cap (V_δ h1) ?_,by change δ _ ∈ V univ; rw [δδ]; exact zero_mem _⟩,fun h4 => ?_⟩
  · rw [h3]; exact sub_mem (V_mono (subset_univ _) hz2) (V_δ h2)
  · obtain ⟨w,hw,hw'⟩:=mem_Ex.1 h4
    refine ⟨cut A z - w,⟨sub_mem h1 (V_sub hw fun x hx => ⟨trivial,fun h => hx.2 h.1⟩),?_⟩,
      cut Aᶜ z + w,⟨add_mem h2 (V_sub hw fun x hx => ⟨trivial,fun h => hx.2 h.2⟩),?_⟩,?_⟩
    · change δ _ ∈ V univ; rw [map_sub]; exact hw'
    · change δ _ ∈ V univ
      have:=sub_mem hz2 hw'
      rw [map_add]; convert this using 1; rw [h3]; abel
    · conv_lhs => rw [← cut_compl A z]
      abel
lemma glue0 (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    {c₁ c₂: Cochain X p} (hc: c₁ - c₂ ∈ V (O₁ ∩ O₂)): ∃ c,c - c₁ ∈ V O₁ ∧ c - c₂ ∈ V O₂:=by
  refine ⟨cut A c₁ + cut Aᶜ c₂,?_,?_⟩
  · have h1: cut Aᶜ (c₁ - c₂) ∈ V O₁:=V_cut' (V_sub hc fun x hx => ⟨hx.1,h' ⟨Or.inl hx.1,hx.2⟩⟩)
    have:=neg_mem h1
    convert this using 1
    nth_rw 2 [← cut_compl A c₁]
    rw [map_sub]; abel
  · have h1: cut A (c₁ - c₂) ∈ V O₂:=V_cut' (V_sub hc fun x hx => ⟨h ⟨Or.inr hx.1,hx.2⟩,hx.1⟩)
    convert h1 using 1
    nth_rw 2 [← cut_compl A c₂]
    rw [map_sub]; abel
lemma glue1 (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    {c₁ c₂: Cochain X p} (hc: c₁ - c₂ ∈ Ex (O₁ ∩ O₂) univ p):
    ∃ c,c - c₁ ∈ Ex O₁ univ p ∧ c - c₂ ∈ Ex O₂ univ p:=by
  cases p with
  | zero => exact glue0 h h' hc
  | succ p =>
    obtain ⟨b,hb⟩:=Ex_open.1 hc
    obtain ⟨c,h1,h2⟩:=glue0 h h' (c₁:=c₁ - δ (cut Aᶜ b)) (c₂:=c₂ + δ (cut A b)) (by
      convert hb using 1
      nth_rw 3 [← cut_compl A b]
      rw [map_add]; abel)
    refine ⟨c,Ex_open.2 ⟨-cut Aᶜ b,?_⟩,Ex_open.2 ⟨cut A b,?_⟩⟩
    · convert h1 using 1; rw [map_neg]; abel
    · convert h2 using 1; abel
def Inj (lam: Cochain X n →ₗ[ℝ] ℝ) (O: Set X) (p q: ℕ): Prop:=∀ c: Cochain X p,δ c ∈ V O →
  (∀ z ∈ Cy univ O q,lam (cu n c z) = 0) → c ∈ Ex O univ p
def Sur (lam: Cochain X n →ₗ[ℝ] ℝ) (O: Set X) (p q: ℕ): Prop:=∀ μ: Cochain X q →ₗ[ℝ] ℝ,
  (∀ z ∈ Ex univ O q,μ z = 0) → ∃ c: Cochain X p,δ c ∈ V O ∧ ∀ z ∈ Cy univ O q,μ z = lam (cu n c z)
def DU (lam: Cochain X n →ₗ[ℝ] ℝ) (O: Set X): Prop:=∀ p q,p + q = n → Inj lam O p q ∧ Sur lam O p q
section pairing
variable {lam: Cochain X n →ₗ[ℝ] ℝ} (hl: ∀ c ∈ Ex univ univ n,lam c = 0)
include hl
lemma lam_V {c: Cochain X n} (h: c ∈ V univ): lam c = 0:=hl _ (V_le_Ex _ _ _ h)
lemma lam_l {c: Cochain X p} {z: Cochain X q} (hc: c ∈ V O) (hz: z ∈ V (univ \ O)):
    lam (cu n c z) = 0:=lam_V hl (V_sup (V_cul hc _) (V_cur _ hz))
lemma lam_congr {c c': Cochain X p} {z: Cochain X q} (hc: c - c' ∈ V O) (hz: z ∈ V (univ \ O)):
    lam (cu n c z) = lam (cu n c' z):=by
  have:=lam_l hl hc hz
  rwa [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at this
lemma lam_r {c: Cochain X p} {z z': Cochain X q} (hz: z - z' ∈ V univ):
    lam (cu n c z) = lam (cu n c z'):=by
  have:=lam_V hl (V_cur (n:=n) c hz)
  rwa [map_sub,map_sub,sub_eq_zero] at this
lemma stokes (hn: p + (q+1) = n) (a: Cochain X p) (b: Cochain X q):
    lam (cu n (δ a) b) = -(-1) ^ p * lam (cu n a (δ b)):=by
  obtain ⟨m,rfl⟩: ∃ m,n = m+1:=⟨p + q,by omega⟩
  have:=hl (δ (cu m a b)) (mem_Ex.2 ⟨cu m a b,V_nil,by simp⟩)
  rw [δ_cu (by omega),map_add,map_smul,smul_eq_mul] at this
  linarith
lemma lam_Exl (hn: p + q = n) {c: Cochain X p} {z: Cochain X q} (hc: c ∈ Ex O univ p)
    (hz: z ∈ Cy univ O q): lam (cu n c z) = 0:=by
  cases p with
  | zero => exact lam_l hl hc hz.1
  | succ p =>
    obtain ⟨b,hb⟩:=Ex_open.1 hc
    rw [lam_congr hl hb hz.1,stokes hl (by omega),lam_V hl (V_cur _ hz.2),mul_zero]
theorem DU.union (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    (h1: DU lam O₁) (h2: DU lam O₂) (h12: DU lam (O₁ ∩ O₂))
    (ht: Cy univ (O₁ ∩ O₂) (n+1) ≤ Ex univ (O₁ ∩ O₂) (n+1)): DU lam (O₁ ∪ O₂):=by
  have s1: ∀ {q},Cy univ O₁ q ≤ Cy univ (O₁ ∪ O₂) q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 (Or.inl h)⟩,hz.2⟩
  have s2: ∀ {q},Cy univ O₂ q ≤ Cy univ (O₁ ∪ O₂) q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 (Or.inr h)⟩,hz.2⟩
  have s3: ∀ {q},Cy univ (O₁ ∩ O₂) q ≤ Cy univ O₁ q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 h.1⟩,hz.2⟩
  have s4: ∀ {q},Cy univ (O₁ ∩ O₂) q ≤ Cy univ O₂ q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 h.2⟩,hz.2⟩
  intro p q hn
  constructor
  · intro c hc hcz
    have e1:=(h1 p q hn).1 c (V_mono subset_union_left hc) fun z hz => hcz z (s1 hz)
    have e2:=(h2 p q hn).1 c (V_mono subset_union_right hc) fun z hz => hcz z (s2 hz)
    cases p with
    | zero => exact V_union e1 e2
    | succ p =>
      obtain ⟨b₁,hb₁⟩:=Ex_open.1 e1
      obtain ⟨b₂,hb₂⟩:=Ex_open.1 e2
      have hn': p + (q+1) = n:=by omega
      let F:=lam ∘ₗ cu (q:=q+1) n (b₁ - b₂)
      obtain ⟨F₁,hF₁,hF₂⟩:=fac (Ex univ O₂ (q+1)) LinearMap.id F (Ex univ O₁ (q+1))
        fun y hy2 hy1 => by
          obtain ⟨w₁,hw₁,hw₁'⟩:=mem_Ex.1 hy1
          obtain ⟨w₂,hw₂,hw₂'⟩:=mem_Ex.1 hy2
          have e3:=hcz (w₁ - w₂) ⟨sub_mem
            (V_sub hw₁ fun x hx => ⟨trivial,fun h => hx.2 (Or.inl h)⟩)
            (V_sub hw₂ fun x hx => ⟨trivial,fun h => hx.2 (Or.inr h)⟩),by
              change δ _ ∈ V univ
              have:=sub_mem hw₂' hw₁'
              convert this using 1; rw [map_sub,LinearMap.id_apply]; abel⟩
          rw [map_sub,map_sub,lam_congr hl hb₁ hw₁,lam_congr hl hb₂ hw₂,stokes hl hn',
            stokes hl hn',← lam_r hl hw₁',← lam_r hl hw₂',← mul_sub] at e3
          have e4:=(mul_eq_zero.1 e3).resolve_left (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))
          simpa [F] using e4
      obtain ⟨a₁,ha₁,ha₁'⟩:=(h1 p (q+1) hn').2 F₁ hF₁
      obtain ⟨a₂,ha₂,ha₂'⟩:=(h2 p (q+1) hn').2 (F - F₁) fun z hz => by
        rw [LinearMap.sub_apply,sub_eq_zero]; exact (hF₂ z hz).symm
      have e5: δ (b₁ - b₂) ∈ V (O₁ ∩ O₂):=by
        have:=sub_mem (V_mono inter_subset_right hb₂) (V_mono inter_subset_left hb₁)
        convert this using 1; rw [map_sub]; abel
      obtain ⟨b,hb,hb'⟩:=glue1 h h' (c₁:=b₁ - a₁) (c₂:=b₂ + a₂) ((h12 p (q+1) hn').1 _ (by
          have:=sub_mem (sub_mem e5 (V_mono inter_subset_left ha₁)) (V_mono inter_subset_right ha₂)
          convert this using 1; simp only [map_sub,map_add]; abel) fun z hz => by
          have e6:=ha₁' z (s3 hz)
          have e7:=ha₂' z (s4 hz)
          simp only [F,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,map_add,
            LinearMap.add_apply] at e6 e7 ⊢
          linarith)
      refine Ex_open.2 ⟨b,V_union ?_ ?_⟩
      · have:=sub_mem (add_mem hb₁ (neg_mem ha₁ |> neg_mem)) (Ex_cy hb)
        convert this using 1; simp only [map_sub]; abel
      · have:=sub_mem (sub_mem hb₂ ha₂) (Ex_cy hb')
        convert this using 1; simp only [map_sub,map_add]; abel
  · intro μ hμ
    obtain ⟨c₁,hc₁,hc₁'⟩:=(h1 p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => Or.inl hx.2) _ hz)
    obtain ⟨c₂,hc₂,hc₂'⟩:=(h2 p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => Or.inr hx.2) _ hz)
    obtain ⟨c,hc,hc'⟩:=glue1 h h' (c₁:=c₁) (c₂:=c₂) ((h12 p q hn).1 _ (by
        rw [map_sub]
        exact sub_mem (V_mono inter_subset_left hc₁) (V_mono inter_subset_right hc₂)) fun z hz => by
        rw [map_sub,LinearMap.sub_apply,map_sub,← hc₁' z (s3 hz),← hc₂' z (s4 hz),sub_self])
    have hcO: δ c ∈ V (O₁ ∪ O₂):=V_union
      (by have:=add_mem (Ex_cy hc) hc₁; rwa [map_sub,sub_add_cancel] at this)
      (by have:=add_mem (Ex_cy hc') hc₂; rwa [map_sub,sub_add_cancel] at this)
    let ν:=μ - lam ∘ₗ cu (q:=q) n c
    have hν1: ∀ z ∈ Cy univ O₁ q,ν z = 0:=fun z hz => by
      have:=lam_Exl hl hn hc hz
      rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at this
      simp only [ν,LinearMap.sub_apply,LinearMap.comp_apply]
      rw [this,hc₁' z hz,sub_self]
    have hν2: ∀ z ∈ Cy univ O₂ q,ν z = 0:=fun z hz => by
      have:=lam_Exl hl hn hc' hz
      rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at this
      simp only [ν,LinearMap.sub_apply,LinearMap.comp_apply]
      rw [this,hc₂' z hz,sub_self]
    have hν: ∀ z ∈ Cy univ (O₁ ∪ O₂) q,δ (cut A z) ∈ Ex univ (O₁ ∩ O₂) (q+1) → ν z = 0:=
      fun z hz hz' => by
        obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩:=(split h h' hz).2 hz'
        rw [map_add,hν1 _ hz₁,hν2 _ hz₂,add_zero]
    cases p with
    | zero =>
      obtain rfl: q = n:=by omega
      exact ⟨c,hcO,fun z hz => sub_eq_zero.1 (hν z hz (ht (split h h' hz).1))⟩
    | succ p =>
      have hn': p + (q+1) = n:=by omega
      obtain ⟨μ',hμ1,hμ2⟩:=fac _ (δ ∘ₗ cut A) ν _ hν
      obtain ⟨b,hb,hb'⟩:=(h12 p (q+1) hn').2 μ' hμ1
      obtain ⟨c₃,h3,h4⟩:=glue0 h h' (c₁:=δ (cut Aᶜ b)) (c₂:=-δ (cut A b)) (by
        convert hb using 1
        nth_rw 3 [← cut_compl A b]
        rw [map_add]; abel)
      have h5: δ c₃ ∈ V (O₁ ∪ O₂):=V_union (by simpa using V_δ h3) (by simpa using V_δ h4)
      refine ⟨c + (-(-1) ^ p: ℝ) • c₃,?_,fun z hz => ?_⟩
      · rw [map_add,map_smul]; exact add_mem hcO (Submodule.smul_mem _ _ h5)
      · have e1: lam (cu n c₃ z) = -(-1) ^ p * ν z:=by
          have e2: δ (cut Aᶜ z) - -δ (cut A z) ∈ V univ:=by
            have: δ z ∈ V univ:=hz.2
            convert this using 1
            nth_rw 3 [← cut_compl A z]
            rw [map_add]; abel
          rw [← hμ2 z hz,LinearMap.comp_apply,hb' _ (split h h' hz).1]
          nth_rw 1 [← cut_compl A z]
          rw [map_add,map_add,lam_congr hl h3 (V_off h hz.1),lam_congr hl h4 (V_off (by
            rwa [union_comm]) (by rw [union_comm]; exact hz.1)),stokes hl hn',map_neg,
            LinearMap.neg_apply,map_neg,stokes hl hn',lam_r hl e2,map_neg,map_neg]
          nth_rw 3 [← cut_compl A b]
          rw [map_add,LinearMap.add_apply,map_add]; ring
        have e3: ((-1: ℝ) ^ p) * (-1) ^ p = 1:=by rw [← mul_pow]; simp
        rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,e1,
          smul_eq_mul]
        simp only [ν,LinearMap.sub_apply,LinearMap.comp_apply]
        linear_combination (lam (cu n c z) - μ z) * e3
end pairing
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X] {O: ℕ → Set X}
lemma glueN (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j))
    (c: ℕ → Cochain X p): ∃ c',∀ i,c' - c i ∈ V (O i):=by
  classical
  refine ⟨fun s => if h: ∃ i,s (vtx 0) ∈ O i then c h.choose s else 0,fun i =>
    V_one (hO i) fun s hs => ?_⟩
  have h: ∃ i,s (vtx 0) ∈ O i:=⟨i,hs _⟩
  have h1: h.choose = i:=by
    by_contra h2
    exact (hd h2).le_bot ⟨h.choose_spec,hs _⟩
  rw [Pi.sub_apply,sub_eq_zero]
  simp only [dif_pos h,h1]
lemma cutO (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j)) (i: ℕ)
    {z: Cochain X q} (hz: z ∈ V (univ \ ⋃ i,O i)):
    cut (O i) z ∈ V (univ \ O i) ∧ z - cut (O i) z ∈ V (O i) ∧
      δ (cut (O i) z) - cut (O i) (δ z) ∈ V univ:=by
  have h1: ∀ {q} {z: Cochain X q},z ∈ V (univ \ ⋃ i,O i) → cut (O i) z ∈ V (univ \ O i):=
    fun hz => V_cut' (V_sub hz fun x hx => ⟨trivial,fun h => by
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      have hij: j ≠ i:=by rintro rfl; exact hx.1.2 hj
      exact (((hd hij).closure_right (hO j)).le_bot ⟨hj,hx.2⟩)⟩)
  have h2: ∀ {q} (z: Cochain X q),z - cut (O i) z ∈ V (O i):=fun z => by
    have:=V_cut_int (O i) z
    rw [(hO i).interior_eq] at this
    convert this using 1
    exact sub_eq_of_eq_add' (cut_compl _ z).symm
  refine ⟨h1 hz,h2 z,V_sup (O:=O i) ?_ (sub_mem (V_δ (h1 hz)) (h1 (V_δ hz)))⟩
  have:=sub_mem (h2 (δ z)) (V_δ (h2 z))
  convert this using 1; rw [map_sub]; abel
lemma cut_Cy (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j)) (i: ℕ)
    {z: Cochain X q} (hz: z ∈ Cy univ (⋃ i,O i) q): cut (O i) z ∈ Cy univ (O i) q:=by
  obtain ⟨h1,-,h3⟩:=cutO hO hd i hz.1
  refine ⟨h1,?_⟩
  have:=add_mem h3 (V_cut (O i) hz.2)
  rw [sub_add_cancel] at this; exact this
lemma cut_Ex (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j)) (i: ℕ)
    {z: Cochain X q} (hz: z ∈ Ex univ (⋃ i,O i) q): cut (O i) z ∈ Ex univ (O i) q:=by
  cases q with
  | zero => exact V_cut _ hz
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hz
    obtain ⟨h1,-,h3⟩:=cutO hO hd i hb
    refine mem_Ex.2 ⟨_,h1,?_⟩
    have:=sub_mem (V_cut (O i) hb') h3
    convert this using 1; rw [map_sub]; abel
lemma fin_sum [CompactSpace X] (hO: ∀ i,IsOpen (O i))
    (hd: Pairwise fun i j => Disjoint (O i) (O j)) {z: Cochain X q}
    (hz: z ∈ V (univ \ ⋃ i,O i)): ∃ F: Finset ℕ,z - ∑ i ∈ F,cut (O i) z ∈ V univ ∧
      ∀ i ∉ F,cut (O i) z ∈ V univ:=by
  classical
  obtain ⟨F,hF⟩:=(supp_closed z).isCompact.elim_finite_subcover O hO fun x hx => by
    by_contra h; exact hx (hz x ⟨trivial,h⟩)
  have h1: ∀ x ∉ ⋃ i ∈ F,O i,Van z x:=fun x hx => by
    by_contra h; exact hx (hF h)
  have h2: ∀ i ∉ F,cut (O i) z ∈ V univ:=fun i hi =>
    V_sup (V_cut _ fun x hx => h1 x fun h => by
      simp only [mem_iUnion] at h
      obtain ⟨j,hj,hxj⟩:=h
      exact (hd (show j ≠ i by rintro rfl; exact hi hj)).le_bot ⟨hxj,hx⟩) (cutO hO hd i hz).1
  refine ⟨F,fun x _ => ?_,h2⟩
  by_cases hx: x ∈ ⋃ i ∈ F,O i
  · simp only [mem_iUnion] at hx
    obtain ⟨j,hj,hxj⟩:=hx
    refine V_mono (singleton_subset_iff.2 hxj) ?_ x rfl
    rw [← Finset.add_sum_erase _ _ hj,← sub_sub]
    refine sub_mem (cutO hO hd j hz).2.1 (sum_mem fun i hi => V_sub (cutO hO hd i hz).1
      fun y hy => ⟨trivial,fun h => (hd (Finset.ne_of_mem_erase hi)).le_bot ⟨h,hy⟩⟩)
  · refine V_pt.1 (sub_mem (V_pt.2 (h1 x hx)) (sum_mem fun i _ => V_cut _ (V_pt.2 (h1 x hx))))
theorem DU.disj [CompactSpace X] {lam: Cochain X n →ₗ[ℝ] ℝ} (hl: ∀ c ∈ Ex univ univ n,lam c = 0)
    (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j))
    (h: ∀ i,DU lam (O i)): DU lam (⋃ i,O i):=by
  have hV: ∀ {q} {c: Cochain X q},(∀ i,c ∈ V (O i)) → c ∈ V (⋃ i,O i):=fun h x hx => by
    obtain ⟨i,hi⟩:=mem_iUnion.1 hx; exact h i x hi
  have hm: ∀ i,O i ⊆ ⋃ i,O i:=fun i => subset_iUnion O i
  intro p q hn
  constructor
  · intro c hc hcz
    have h1:=fun i => (h i p q hn).1 c (V_mono (hm i) hc) fun z hz => hcz z
      ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 (hm i h)⟩,hz.2⟩
    cases p with
    | zero => exact hV h1
    | succ p =>
      choose b hb using fun i => Ex_open.1 (h1 i)
      obtain ⟨b',hb'⟩:=glueN hO hd b
      refine Ex_open.2 ⟨b',hV fun i => ?_⟩
      have:=sub_mem (hb i) (V_δ (hb' i))
      convert this using 1; rw [map_sub]; abel
  · intro μ hμ
    choose c hc hc' using fun i => (h i p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => hm i hx.2) _ hz)
    obtain ⟨c',h1⟩:=glueN hO hd c
    refine ⟨c',hV fun i => ?_,fun z hz => ?_⟩
    · have:=add_mem (V_δ (h1 i)) (hc i)
      rwa [map_sub,sub_add_cancel] at this
    · obtain ⟨F,hF,-⟩:=fin_sum hO hd hz.1
      have h2:=hμ _ (V_le_Ex _ _ _ hF)
      rw [map_sub,sub_eq_zero,map_sum] at h2
      rw [h2,lam_r hl hF,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3:=cut_Cy hO hd i hz
      rw [hc' i _ h3,lam_congr hl (h1 i) h3.1]
lemma DU.empty {lam: Cochain X n →ₗ[ℝ] ℝ}: DU lam (∅: Set X):=fun p q _ =>
  ⟨fun c _ _ => V_le_Ex _ _ _ fun _ h => h.elim,fun μ hμ => ⟨0,fun _ h => h.elim,fun z hz => by
    rw [hμ z (V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial,fun h => h⟩)),map_zero,
      LinearMap.zero_apply,map_zero]⟩⟩
end
variable [TopologicalSpace M] [ChartedSpace (E n) M] [CompactSpace M] [T2Space M]
lemma Pt.cy {x: M} {w: Cochain M n} (h: Pt x w) {O: Set M} (hx: x ∈ O): w ∈ Cy univ O n:=by
  obtain ⟨h1,O',hO',hx',h2⟩:=h
  refine ⟨V_sub h1 fun y hy => ⟨trivial,fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx)⟩,?_⟩
  have h3: δ w ∈ V O':=by
    have:=(Ex_le_Cy _ _ _ h2).2
    change δ _ ∈ V O' at this
    rwa [map_sub,δ_ω,sub_zero] at this
  exact V_sup h3 (V_δ (V_sub h1 fun y hy => ⟨trivial,fun h => hy.2 (by
    rw [mem_singleton_iff.1 h]; exact hx')⟩))
lemma PA.empty: PA n (∅: Set M) where
  top q _ z hz:=V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial,fun h => h⟩)
  span z hz:=Submodule.mem_sup_left (V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial,fun h => h⟩))
  ex:=⟨0,fun _ _ => rfl,fun _ h => h.elim⟩
lemma span_mono {O O': Set M} (h: O ⊆ O'):
    Ex univ O n ⊔ Submodule.span ℝ {w | ∃ x ∈ O,Pt x w} ≤
      Ex univ O' n ⊔ Submodule.span ℝ {w | ∃ x ∈ O',Pt x w}:=
  sup_le_sup (Ex_mono (fun _ hx => h hx.2) _)
    (Submodule.span_mono fun _ ⟨x,hx,hw⟩ => ⟨x,h hx,hw⟩)
theorem PA.union {A O₁ O₂: Set M} (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁)
    (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂) (h1: PA n O₁) (h2: PA n O₂) (h12: PA n (O₁ ∩ O₂)):
    PA n (O₁ ∪ O₂) where
  top q hq z hz:=by
    obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩:=(split h h' hz).2 (h12.top _ (by omega) (split h h' hz).1)
    exact add_mem (Ex_mono (fun x hx => Or.inl hx.2) _ (h1.top q hq hz₁))
      (Ex_mono (fun x hx => Or.inr hx.2) _ (h2.top q hq hz₂))
  span z hz:=by
    obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩:=(split h h' hz).2 (h12.top _ (by omega) (split h h' hz).1)
    exact add_mem (span_mono subset_union_left (h1.span hz₁))
      (span_mono subset_union_right (h2.span hz₂))
  ex:=by
    obtain ⟨l₁,h3,h4⟩:=h1.ex
    obtain ⟨l₂,h5,h6⟩:=h2.ex
    obtain ⟨l,h7,h8⟩:=fac (Cy univ O₂ n) LinearMap.id (l₂ - l₁) (Cy univ O₁ n) fun z hz2 hz1 => by
      obtain ⟨e,he,w,hw,rfl⟩:=Submodule.mem_sup.1 (h12.span ⟨V_cap hz1.1 hz2.1,hz1.2⟩)
      have h9: ∀ w ∈ Submodule.span ℝ {w | ∃ x ∈ O₁ ∩ O₂,Pt x w},(l₂ - l₁) w = 0:=fun w hw => by
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨x,hx,hw⟩:=hw
          rw [LinearMap.sub_apply,h4 x hx.1 w hw,h6 x hx.2 w hw,sub_self]
        | zero => exact map_zero _
        | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
        | smul a x _ hx => rw [map_smul,hx,smul_zero]
      rw [map_add,h9 w hw,LinearMap.sub_apply,h3 e (Ex_mono (fun x hx => hx.2.1) _ he),
        h5 e (Ex_mono (fun x hx => hx.2.2) _ he),sub_self,add_zero]
    have e1: ∀ z ∈ Cy univ O₁ n,(l₁ + l) z = l₁ z:=fun z hz => by
      rw [LinearMap.add_apply,h7 z hz,add_zero]
    have e2: ∀ z ∈ Cy univ O₂ n,(l₁ + l) z = l₂ z:=fun z hz => by
      have:=h8 z hz
      rw [LinearMap.id_apply,LinearMap.sub_apply] at this
      rw [LinearMap.add_apply,this]; ring
    refine ⟨l₁ + l,fun c hc => ?_,fun x hx w hw => ?_⟩
    · have e3: ∀ {c},c ∈ V univ → (l₁ + l) c = 0:=fun hc => by
        have:=V_le_Ex univ O₁ n hc
        rw [e1 _ (Ex_le_Cy _ _ _ this),h3 _ this]
      cases n with
      | zero => exact e3 hc
      | succ n =>
        obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hc
        have e4: δ (cut A b) ∈ Ex univ O₁ (n+1):=mem_Ex.2 ⟨_,V_off h hb,by simp⟩
        have e5: δ (cut Aᶜ b) ∈ Ex univ O₂ (n+1):=mem_Ex.2 ⟨_,V_off (by rwa [union_comm])
          (by rw [union_comm]; exact hb),by simp⟩
        rw [← sub_add_cancel c (δ b),map_add,e3 hb']
        nth_rw 1 [← cut_compl A b]
        rw [map_add,map_add,e1 _ (Ex_le_Cy _ _ _ e4),e2 _ (Ex_le_Cy _ _ _ e5),h3 _ e4,h5 _ e5]
        simp
    · rcases hx with hx | hx
      · rw [e1 w (hw.cy hx),h4 x hx w hw]
      · rw [e2 w (hw.cy hx),h6 x hx w hw]
theorem PA.disj {O: ℕ → Set M} (hO: ∀ i,IsOpen (O i))
    (hd: Pairwise fun i j => Disjoint (O i) (O j)) (h: ∀ i,PA n (O i)): PA n (⋃ i,O i) where
  top q hq z hz:=by
    obtain ⟨F,hF,-⟩:=fin_sum hO hd hz.1
    rw [← sub_add_cancel z (∑ i ∈ F,cut (O i) z)]
    exact add_mem (V_le_Ex _ _ _ hF) (sum_mem fun i _ =>
      Ex_mono (fun x hx => subset_iUnion O i hx.2) _ ((h i).top q hq (cut_Cy hO hd i hz)))
  span z hz:=by
    obtain ⟨F,hF,-⟩:=fin_sum hO hd hz.1
    rw [← sub_add_cancel z (∑ i ∈ F,cut (O i) z)]
    exact add_mem (Submodule.mem_sup_left (V_le_Ex _ _ _ hF)) (sum_mem fun i _ =>
      span_mono (subset_iUnion O i) ((h i).span (cut_Cy hO hd i hz)))
  ex:=by
    choose l h1 h2 using fun i => (h i).ex
    have hV: ∀ i,∀ c ∈ V univ,l i c = 0:=fun i c hc => h1 i c (V_le_Ex _ _ _ hc)
    have hf: ∀ z ∈ Cy univ (⋃ i,O i) n,(Function.support fun i => l i (cut (O i) z)).Finite:=
      fun z hz => by
        obtain ⟨F,-,hF⟩:=fin_sum hO hd hz.1
        refine F.finite_toSet.subset fun i hi => ?_
        by_contra h; exact hi (hV i _ (hF i h))
    let g: Cy univ (⋃ i,O i) n →ₗ[ℝ] ℝ:=
      { toFun:=fun z => ∑ᶠ i,l i (cut (O i) z.1)
        map_add':=fun a b => by
          rw [← finsum_add_distrib (hf a.1 a.2) (hf b.1 b.2)]
          exact finsum_congr fun i => by rw [Submodule.coe_add,map_add,map_add]
        map_smul':=fun r a => by
          rw [RingHom.id_apply,smul_finsum' _ (hf a.1 a.2)]
          exact finsum_congr fun i => by rw [Submodule.coe_smul,map_smul,map_smul] }
    obtain ⟨lam,hlam⟩:=g.exists_extend
    have h3: ∀ z (hz: z ∈ Cy univ (⋃ i,O i) n),lam z = ∑ᶠ i,l i (cut (O i) z):=fun z hz =>
      LinearMap.congr_fun hlam ⟨z,hz⟩
    refine ⟨lam,fun c hc => ?_,fun x hx w hw => ?_⟩
    · rw [h3 c (Ex_le_Cy _ _ _ hc)]
      exact finsum_eq_zero_of_forall_eq_zero fun i => h1 i _ (cut_Ex hO hd i hc)
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hx
      have h4:=cutO hO hd i (hw.cy hx).1
      rw [h3 w (hw.cy hx),finsum_eq_single _ i]
      · have h5:=hV i _ (V_sup h4.2.1 (sub_mem (hw.cy hi).1 h4.1))
        rw [map_sub,sub_eq_zero] at h5
        rw [← h5]; exact h2 i x hi w hw
      · intro j hj
        refine hV j _ (V_sup (O:=O j) (V_cut _ (V_sub hw.1 fun y hy => ⟨trivial,fun h => ?_⟩))
          (cutO hO hd j (hw.cy hx).1).1)
        rw [mem_singleton_iff.1 h] at hy
        exact (hd hj).le_bot ⟨hy,hi⟩
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X] (𝓑: Set (Set X)) (P: Set X → Prop)
structure Br: Prop where
  op: ∀ B ∈ 𝓑,IsOpen B
  i: ∀ B ∈ 𝓑,∀ B' ∈ 𝓑,B ∩ B' ∈ 𝓑
  e: P ∅
  b: ∀ B ∈ 𝓑,P B
  u: ∀ O₁ O₂,IsOpen O₁ → IsOpen O₂ → P O₁ → P O₂ → P (O₁ ∩ O₂) → P (O₁ ∪ O₂)
  d: ∀ O: ℕ → Set X,(∀ i,IsOpen (O i)) → (Pairwise fun i j => Disjoint (O i) (O j)) →
    (∀ i,P (O i)) → P (⋃ i,O i)
variable {𝓑 P} (h: Br 𝓑 P)
include h
end
variable [TopologicalSpace M] [ChartedSpace (E n) M]
end MO362233Germ
namespace MO362233Lagr
def Lagr {V: Type*} [AddCommGroup V] [Module ℝ V] (B: LinearMap.BilinForm ℝ V)
    (L: Submodule ℝ V): Prop:=∀ x,x ∈ L ↔ ∀ y ∈ L,B x y = 0
variable {ι: Type*} [Fintype ι]
lemma Lagr.congr {V V': Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    {B: LinearMap.BilinForm ℝ V} {B': LinearMap.BilinForm ℝ V'} (e: V ≃ₗ[ℝ] V')
    (he: ∀ x y,B' (e x) (e y) = B x y) {L: Submodule ℝ V} (hL: Lagr B L):
    Lagr B' (L.map e.toLinearMap):=by
  intro x
  obtain ⟨x,rfl⟩:=e.surjective x
  constructor
  · rintro ⟨x',hx',hxx⟩ _ ⟨y,hy,rfl⟩
    have: x' = x:=e.injective hxx
    subst this
    exact (he _ _).trans ((hL _).mp hx' y hy)
  · intro h
    exact ⟨x,(hL x).mpr fun y hy => by rw [← he]; exact h _ ⟨y,hy,rfl⟩,rfl⟩
lemma Lagr.neg {V: Type*} [AddCommGroup V] [Module ℝ V] {B: LinearMap.BilinForm ℝ V}
    {L: Submodule ℝ V} (hL: Lagr B L): Lagr (-B) L:=by
  intro x
  rw [hL x]
  simp
end MO362233Lagr
namespace MO362233Lagr
lemma reduce {V: Type} [AddCommGroup V] [Module ℝ V] (B: LinearMap.BilinForm ℝ V)
    (hs: ∀ x y,B x y = B y x)
    (hr: ∀ f: V →ₗ[ℝ] ℝ,(∀ x,(∀ y,B x y = 0) → f x = 0) → ∃ u,∀ v,f v = B u v):
    ∃ (V₁: Submodule ℝ V) (π: V →ₗ[ℝ] V₁),FiniteDimensional ℝ V₁ ∧ (∀ x: V₁,π x = x) ∧
      (∀ x y,B (π x) y = B x y) ∧ ∀ x: V₁,(∀ y: V₁,B x y = 0) → x = 0:=by
  obtain ⟨V₁,hV⟩:=(LinearMap.ker B).exists_isCompl
  let π:=V₁.linearProjOfIsCompl _ hV.symm
  have h1: ∀ x: V₁,π x = x:=fun x => Submodule.linearProjOfIsCompl_apply_left _ _
  have h2: ∀ x y,B (π x) y = B x y:=fun x y => by
    have h3: π (x - π x) = 0:=by rw [map_sub,h1,sub_self]
    have h4: x - π x ∈ LinearMap.ker B:=by
      exact (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hV.symm).1 h3
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at h4
    rw [← h4]
  have h5: ∀ x: V₁,(∀ y: V₁,B x y = 0) → x = 0:=fun x hx => by
    have: (x: V) ∈ LinearMap.ker B:=LinearMap.mem_ker.2 (LinearMap.ext fun y => by
      rw [LinearMap.zero_apply,hs,← h2,hs]; exact hx _)
    exact Subtype.ext ((Submodule.disjoint_def.1 hV.symm.disjoint) x x.2 this)
  refine ⟨V₁,π,?_,h1,h2,h5⟩
  by_contra h
  let Φ: V₁ →ₗ[ℝ] Module.Dual ℝ V₁:=(B.compl₁₂ V₁.subtype V₁.subtype)
  have h6: Function.Surjective Φ:=fun f => by
    obtain ⟨u,hu⟩:=hr (f ∘ₗ π) fun x hx => by
      have: π x = 0:=h5 _ fun y => by rw [h2]; exact hx _
      rw [LinearMap.comp_apply,this,map_zero]
    refine ⟨π u,LinearMap.ext fun v => ?_⟩
    change B (π u) v = f v
    rw [h2,← hu,LinearMap.comp_apply,h1]
  have h7: Cardinal.aleph0 ≤ Module.rank ℝ V₁:=by
    by_contra h8
    exact h (Module.rank_lt_aleph0_iff.1 (not_le.1 h8))
  exact absurd (LinearMap.rank_le_of_surjective Φ h6) (not_le.2 (rank_lt_rank_dual h7))
end MO362233Lagr
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
open scoped Manifold ContDiff
variable {M X Y: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X] [TopologicalSpace Y]
theorem hom_loc {N: Set Y} (hN: IsOpen N) {F: Y × ℝ → X} (hF: ContinuousOn F (N ×ˢ univ))
    {G: Set X} (hG: ∀ y ∈ N,∀ t,F (y,t) ∈ G) {c: Cochain X p} (hc: δ c ∈ V G):
    pull (fun y => F (y,1)) c - pull (fun y => F (y,0)) c ∈ Ex N univ p:=by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨y₀,hy₀⟩
  · exact V_le_Ex _ _ _ fun _ h => h.elim
  let F': ↥N × ℝ → X:=fun y => F (y.1,y.2)
  have hF': Continuous F':=hF.comp_continuous (by fun_prop) fun y => ⟨y.1.2,trivial⟩
  have h1: pull F' c ∈ Cy univ (univ ×ˢ univ) p:=⟨fun x hx => absurd ⟨trivial,trivial⟩ hx.2,
    V_sub (V_pull (c:=δ c) hc isOpen_univ hF'.continuousOn) fun y _ => ⟨trivial,hG _ y.1.2 _⟩⟩
  have h2:=hom isClosed_univ h1 0 1
  let r: Y → ↥N:=fun y => if h: y ∈ N then ⟨y,h⟩ else ⟨y₀,hy₀⟩
  have hr: ∀ y (h: y ∈ N),r y = ⟨y,h⟩:=fun y h => dif_pos h
  have hrc: ContinuousOn r N:=by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_id (X:=↥N)).congr fun y => (hr y.1 y.2).symm
  have h3:=Ex_pull (O:=univ) (S:=univ) (O':=N) (S':=univ) hN hrc (fun _ _ => trivial)
    (fun _ _ => trivial) h2
  have h4: ∀ t: ℝ,pull (fun y => F (y,t)) c - pull r (pull (fun y => (y,t)) (pull F' c)) ∈ V N:=
    fun t => V_one hN fun s hs => sub_eq_zero.2 (congrArg c (funext fun x => by
      change F (s x,t) = F ((r (s x)).1,t); rw [hr _ (hs x)]))
  have:=add_mem h3 (V_le_Ex N univ p (sub_mem (h4 1) (h4 0)))
  convert this using 1
  rw [map_sub]; abel
end
variable [TopologicalSpace M]
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
open scoped Manifold ContDiff
variable {M X Y: Type} {p q m n k: ℕ}
variable [TopologicalSpace M] [ChartedSpace (E n) M]
lemma sd {Z: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f: M → Z} {x₀: M}
    (hf: ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,Z) ∞ f x₀):
    HasStrictFDerivAt (f ∘ (chartAt (E n) x₀).symm)
      (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,Z) f x₀: E n →L[ℝ] Z) (chartAt (E n) x₀ x₀):=by
  have h1:=(contMDiffAt_iff.1 hf).2
  simp only [mfld_simps] at h1
  have h2:=(h1.contDiffAt Filter.univ_mem).hasStrictFDerivAt (by simp)
  have h3: mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,Z) f x₀ =
      fderiv ℝ (f ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x₀):=by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv]
    simp only [mfld_simps,fderivWithin_univ]
    rfl
  rw [h3]; exact h2
variable [CompactSpace M] [T2Space M]
end MO362233Germ
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff
abbrev D (d: ℕ):=E (4*d+4)
abbrev G (d: ℕ):={p: D d →L[ℝ] D d // p ∘L p = p}
def Realized {d: ℕ} {X: Type} [TopologicalSpace X] [ChartedSpace (E d) X]
    (g: C(X,G d)): Prop:=
  ∃ j: ℝ × X → D d,ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) ∞ j ∧
    ∀ x, let f:=mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) j (0,x)
         Injective f ∧ range (g x).1 = range f
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MeasureTheory
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/mo-300802.lean#L385-L619 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/statements/mo-300802.lean
lemma measure_image_eq_zero_of_lt {d D: ℕ} (hdD: d < D)
    {s: Set (Fin d → ℝ)} {f: (Fin d → ℝ) → (Fin D → ℝ)}
    (hf: ∀ x ∈ s,DifferentiableAt ℝ f x):
    volume (f '' s) = 0:=by
  let projL: (Fin D → ℝ) →ₗ[ℝ] (Fin d → ℝ):=
    { toFun:=fun v i => v ⟨i.1,Nat.lt_trans i.2 hdD⟩
      map_add':=fun _ _ => rfl
      map_smul':=fun _ _ => rfl }
  let proj: (Fin D → ℝ) →L[ℝ] (Fin d → ℝ):=projL.toContinuousLinearMap
  let F: (Fin D → ℝ) → (Fin D → ℝ):=fun v => f (proj v)
  let S: Set (Fin D → ℝ):=proj ⁻¹' s
  have hImg: f '' s = F '' S:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let v: Fin D → ℝ:=fun k => if hk: k.1 < d then x ⟨k.1,hk⟩ else 0
      have hpv: proj v = x:=by
        ext i
        change (if hk: i.1 < d then x ⟨i.1,hk⟩ else 0) = x i
        simp [i.2]
      exact ⟨v,by simpa [S,hpv] using hx,by simp [F,hpv]⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨proj v,hv,rfl⟩
  rw [hImg]
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f':=fun v => (fderiv ℝ f (proj v)).comp proj)
    (fun v hv => ((hf (proj v) hv).hasFDerivAt.comp v proj.hasFDerivAt).hasFDerivWithinAt)
    (fun v _ => ?_)
  let e: Fin D → ℝ:=Pi.single (M:=fun _: Fin D => ℝ) ⟨d,hdD⟩ (1: ℝ)
  have hpe: proj e = 0:=by
    ext i
    change Pi.single (M:=fun _: Fin D => ℝ) (⟨d,hdD⟩: Fin D) (1: ℝ) ⟨i.1,Nat.lt_trans i.2 hdD⟩ = 0
    have hne: (⟨i.1,Nat.lt_trans i.2 hdD⟩: Fin D) ≠ ⟨d,hdD⟩:=by
      intro h
      have:=congrArg Fin.val h
      exact Nat.ne_of_lt i.2 this
    simp [Pi.single_eq_of_ne hne]
  have hker: ((fderiv ℝ f (proj v)).comp proj) e = 0:=by
    simp [hpe]
  change LinearMap.det (((fderiv ℝ f (proj v)).comp proj).toLinearMap) = 0
  rw [← LinearMap.det_toMatrix' (((fderiv ℝ f (proj v)).comp proj).toLinearMap)]
  refine Matrix.det_eq_zero_of_column_eq_zero ⟨d,hdD⟩ fun i => ?_
  rw [LinearMap.toMatrix'_apply]
  exact congrFun hker i
noncomputable def applyLin {R r: ℕ} (L: Fin R → E r): (Fin R → ℝ) →L[ℝ] E r:=
  LinearMap.toContinuousLinearMap
    { toFun:=fun w => ∑ k: Fin R,w k • L k
      map_add':=fun u v => by
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul':=fun c u => by
        simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }
lemma applyLin_apply {R r: ℕ} (L: Fin R → E r) (w: Fin R → ℝ):
    applyLin L w = ∑ k: Fin R,w k • L k:=rfl
lemma measure_image_prod_eq_zero_of_lt {d D: ℕ} (hdD: d < D)
    {V: Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e: V ≃L[ℝ] (Fin d → ℝ))
    {s: Set V} {f: V → (Fin D → ℝ)}
    (hf: ∀ x ∈ s,DifferentiableAt ℝ f x):
    volume (f '' s) = 0:=by
  have hImg: f '' s = (f ∘ e.symm) '' (e '' s):=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e x,⟨x,hx,rfl⟩,by simp⟩
    · rintro ⟨u,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,by simp⟩
  rw [hImg]
  refine measure_image_eq_zero_of_lt hdD fun u hu => ?_
  rcases hu with ⟨x,hx,rfl⟩
  have h1: DifferentiableAt ℝ f (e.symm (e x)):=by simpa using hf x hx
  exact h1.comp (e x) e.symm.differentiableAt
lemma solve_column {R' r: ℕ} (i: Fin (R' + 1)) (L: Fin (R' + 1) → E r)
    (w: Fin (R' + 1) → ℝ) (v: E r) (hwi: w i ≠ 0)
    (heq: applyLin L w = v):
    L = Fin.insertNth i
      ((w i)⁻¹ • (v - ∑ k: Fin R',w (i.succAbove k) • (Fin.removeNth i L) k))
      (Fin.removeNth i L):=by
  have hsum: applyLin L w = w i • L i + ∑ k: Fin R',w (i.succAbove k) • (Fin.removeNth i L) k:=by
    rw [applyLin_apply,Fin.sum_univ_succAbove _ i]
    rfl
  have hLi: L i = (w i)⁻¹ • (v - ∑ k: Fin R',w (i.succAbove k) • (Fin.removeNth i L) k):=by
    have h1: w i • L i = v - ∑ k: Fin R',w (i.succAbove k) • (Fin.removeNth i L) k:=by
      rw [← heq,hsum,add_sub_cancel_right]
    rw [← h1,inv_smul_smul₀ hwi]
  rw [← hLi]
  exact (Fin.insertNth_self_removeNth i L).symm
lemma differentiableAt_insertNth {R' r: ℕ} (i: Fin (R' + 1))
    {V: Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g: V → E r} {h: V → (Fin R' → E r)} {x: V}
    (hg: DifferentiableAt ℝ g x) (hh: DifferentiableAt ℝ h x):
    DifferentiableAt ℝ (fun p => Fin.insertNth (α:=fun _ => E r) i (g p) (h p)) x:=by
  refine differentiableAt_pi.2 fun k => ?_
  refine Fin.succAboveCases i ?_ ?_ k
  · simpa using hg
  · intro j
    simpa using (differentiableAt_pi.1 hh j)
section
variable {ι: Type} [Countable ι] {r R: ℕ}
variable {P: Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
lemma low_image {V: Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (h: Module.finrank ℝ V < r) {s: Set V} {f: V → E r}
    (hf: ∀ x ∈ s,DifferentiableAt ℝ f x): volume (f '' s) = 0:=by
  obtain ⟨e⟩: Nonempty (V ≃L[ℝ] E (Module.finrank ℝ V)):=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [E])
  exact measure_image_prod_eq_zero_of_lt h e hf
theorem linear_avoidance (hd: Module.finrank ℝ P < r)
    (s: ι → Set P) (w: ι → P → E R) (v: ι → P → E r)
    (hw: ∀ a,∀ x ∈ s a,DifferentiableAt ℝ (w a) x)
    (hv: ∀ a,∀ x ∈ s a,DifferentiableAt ℝ (v a) x):
    ∃ L: E R →L[ℝ] E r,∀ a,∀ x ∈ s a,w a x ≠ 0 → L (w a x) ≠ v a x:=by
  cases R with
  | zero => exact ⟨0,fun _ _ _ h ↦ (h (Subsingleton.elim _ _)).elim⟩
  | succ R =>
    obtain ⟨e⟩: Nonempty ((Fin (R+1) → E r) ≃L[ℝ] E ((R+1)*r)):=
      FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
        (by simp [E,Module.finrank_pi_fintype])
    let U (a: ι) (i: Fin (R+1)): Set ((Fin R → E r) × P):=
      {z | z.2 ∈ s a ∧ w a z.2 i ≠ 0}
    let φ (a: ι) (i: Fin (R+1)) (z: (Fin R → E r) × P):=
      e (Fin.insertNth i ((w a z.2 i)⁻¹ •
        (v a z.2 - ∑ k: Fin R,w a z.2 (i.succAbove k) • z.1 k)) z.1)
    let Bad:=⋃ a,⋃ i,φ a i '' U a i
    have hBad: volume Bad = 0:=by
      refine measure_iUnion_null fun a ↦ measure_iUnion_null fun i ↦ low_image ?_ ?_
      · simp only [Module.finrank_prod,E,Module.finrank_pi_fintype,Module.finrank_self,
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_id,mul_one]
        rw [add_mul,one_mul]
        omega
      · intro z hz
        have hwz: DifferentiableAt ℝ (fun x: (Fin R → E r) × P ↦ w a x.2) z:=
          (hw a _ hz.1).comp z differentiableAt_snd
        have hvz: DifferentiableAt ℝ (fun x: (Fin R → E r) × P ↦ v a x.2) z:=
          (hv a _ hz.1).comp z differentiableAt_snd
        have hsum: DifferentiableAt ℝ (fun x: (Fin R → E r) × P ↦
            ∑ k: Fin R,w a x.2 (i.succAbove k) • x.1 k) z:=
          DifferentiableAt.fun_sum fun k _ ↦
            (differentiableAt_pi.1 hwz (i.succAbove k)).smul
              (differentiableAt_pi.1 differentiableAt_fst k)
        exact e.differentiableAt.comp z (differentiableAt_insertNth i
          (((differentiableAt_pi.1 hwz i).inv hz.2).smul (hvz.sub hsum)) differentiableAt_fst)
    have hc: Badᶜ.Nonempty:=by
      by_contra h
      rw [not_nonempty_iff_eq_empty,compl_empty_iff] at h
      rw [h] at hBad
      exact isOpen_univ.measure_ne_zero volume univ_nonempty hBad
    obtain ⟨A,hA⟩:=hc
    let L:=e.symm A
    refine ⟨applyLin L,fun a x hx hn he ↦ hA ?_⟩
    obtain ⟨i,hi⟩:=Function.ne_iff.mp hn
    change w a x i ≠ 0 at hi
    refine mem_iUnion.2 ⟨a,mem_iUnion.2 ⟨i,(Fin.removeNth i L,x),⟨hx,hi⟩,?_⟩⟩
    dsimp only [φ]
    rw [← solve_column i L (w a x) (v a x) hi he]
    exact e.apply_symm_apply A
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/mo-300802.lean#L385-L619 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/statements/mo-300802.lean
lemma mfderiv_chartAt_bijective {B: Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M: Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ,B)) ∞ M]
    (p x: M) (hx: x ∈ (chartAt B p).source):
    Bijective (mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) (chartAt B p) x):=by
  let φ:=chartAt B p
  have hφ: MDifferentiableAt (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ x:=
    ((contMDiffOn_chart (I:=𝓘(ℝ,B)) (n:=∞) (x:=p)).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφs: MDifferentiableAt (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x):=
    ((contMDiffOn_chart_symm (I:=𝓘(ℝ,B)) (n:=∞) (x:=p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
  have hleft: ∀ u: TangentSpace (𝓘(ℝ,B)) x,
      mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x) (mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ x u) = u:=by
    intro u
    have h1:=mfderiv_comp_apply x hφs hφ u
    have hev: (φ.symm ∘ φ) =ᶠ[𝓝 x] id:=by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      exact φ.left_inv hy
    rw [← h1,hev.mfderiv_eq,mfderiv_id]
    rfl
  have hright: ∀ v: TangentSpace (𝓘(ℝ,B)) (φ x),
      mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ x (mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x) v) = v:=by
    intro v
    have h1:=mfderiv_comp_apply_of_eq (φ x) hφ hφs (φ.left_inv hx) v
    have hev: (φ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id:=by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with y hy
      exact φ.right_inv hy
    rw [← h1,hev.mfderiv_eq,mfderiv_id]
    rfl
  exact ⟨fun u v huv => by rw [← hleft u,← hleft v,huv],
    fun v => ⟨mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x) v,hright v⟩⟩
lemma mfderiv_eq_fderiv_comp_chart {B: Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M: Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ,B)) ∞ M]
    {F: Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f: M → F} (hf: ContMDiff (𝓘(ℝ,B)) 𝓘(ℝ,F) ∞ f)
    (p x: M) (hx: x ∈ (chartAt B p).source):
    mfderiv (𝓘(ℝ,B)) 𝓘(ℝ,F) f x =
      (fderiv ℝ (f ∘ (chartAt B p).symm) (chartAt B p x)).comp
        (mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) (chartAt B p) x):=by
  let φ:=chartAt B p
  have hφ: MDifferentiableAt (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ x:=
    ((contMDiffOn_chart (I:=𝓘(ℝ,B)) (n:=∞) (x:=p)).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφs: MDifferentiableAt (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x):=
    ((contMDiffOn_chart_symm (I:=𝓘(ℝ,B)) (n:=∞) (x:=p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
  have hf_diff: MDifferentiableAt (𝓘(ℝ,B)) 𝓘(ℝ,F) f (φ.symm (φ x)):=by
    rw [φ.left_inv hx]; exact (hf x).mdifferentiableAt (by simp)
  have hcomp_diff: MDifferentiableAt (𝓘(ℝ,B)) 𝓘(ℝ,F) (f ∘ φ.symm) (φ x):=
    hf_diff.comp (φ x) hφs
  have hev: f =ᶠ[𝓝 x] (f ∘ φ.symm) ∘ φ:=by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp [φ.left_inv hy]
  rw [hev.mfderiv_eq,mfderiv_comp x hcomp_diff hφ,mfderiv_eq_fderiv]
  rfl
lemma contDiffOn_comp_chart_symm {B: Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M: Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ,B)) ∞ M]
    {F: Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f: M → F} (hf: ContMDiff (𝓘(ℝ,B)) 𝓘(ℝ,F) ∞ f) (p: M):
    ContDiffOn ℝ ∞ (f ∘ (chartAt B p).symm) (chartAt B p).target:=by
  let φ:=chartAt B p
  have hmd: ContMDiffOn (𝓘(ℝ,B)) 𝓘(ℝ,F) ∞ (f ∘ φ.symm) φ.target:=
    hf.comp_contMDiffOn (contMDiffOn_chart_symm (I:=𝓘(ℝ,B)) (x:=p))
  exact (contMDiffOn_iff_contDiffOn.1 hmd)
lemma contDiffAt_comp_chart_symm {B: Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M: Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ,B)) ∞ M]
    {F: Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f: M → F} (hf: ContMDiff (𝓘(ℝ,B)) 𝓘(ℝ,F) ∞ f) (p: M)
    {y: B} (hy: y ∈ (chartAt B p).target):
    ContDiffAt ℝ ∞ (f ∘ (chartAt B p).symm) y:=
  (contDiffOn_comp_chart_symm hf p).contDiffAt ((chartAt B p).open_target.mem_nhds hy)
lemma differentiableAt_fderiv_apply_of_contDiffAt
    {E F: Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g: E → F} {y v: E} (hg: ContDiffAt ℝ ∞ g y):
    DifferentiableAt ℝ (fun p: E × E => fderiv ℝ g p.1 p.2) (y,v):=by
  have hfd: DifferentiableAt ℝ (fderiv ℝ g) y:=
    (hg.fderiv_right (m:=(1: ℕ∞)) (by norm_cast)).differentiableAt (by simp)
  exact (hfd.comp (y,v) differentiableAt_fst).clm_apply differentiableAt_snd
section
variable {B: Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {M: Type} [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M]
    {s: Set M} {R r: ℕ} {ι: Type} [Countable ι]
theorem avoid_jet (hs: IsCompact s) (hd: 2 * Module.finrank ℝ B+1 < r)
    {f: M → E R} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E R) ∞ f)
    {g: ι → M → E r} (hg: ∀ i,ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E r) ∞ (g i)):
    ∃ L: E R →L[ℝ] E r,∀ x ∈ s,∀ u,
      mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E R) f x u ≠ 0 →
      ∀ i (a: ℝ),L (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E R) f x u) ≠
        a • mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E r) (g i) x u:=by
  obtain ⟨t,ht⟩:=hs.elim_finite_subcover (fun x ↦ (chartAt B x).source)
    (fun x ↦ (chartAt B x).open_source) (fun x _ ↦ mem_iUnion.2 ⟨x,mem_chart_source B x⟩)
  let U (p: ↥t × ι): Set ((B × B) × ℝ):=
    {z | z.1.1 ∈ (chartAt B p.1.val).target}
  let F (p: ↥t × ι) (z: (B × B) × ℝ):=
    fderiv ℝ (f ∘ (chartAt B p.1.val).symm) z.1.1 z.1.2
  let H (p: ↥t × ι) (z: (B × B) × ℝ):=
    z.2 • fderiv ℝ (g p.2 ∘ (chartAt B p.1.val).symm) z.1.1 z.1.2
  have hdim: Module.finrank ℝ ((B × B) × ℝ) < r:=by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,← two_mul]
    exact hd
  obtain ⟨L,hL⟩:=linear_avoidance hdim U F H
    (by
      intro p z hz
      have hv:=differentiableAt_fderiv_apply_of_contDiffAt (v:=z.1.2)
        (contDiffAt_comp_chart_symm hf p.1.val (y:=z.1.1) hz)
      have h0:=hv.comp (f:=Prod.fst) z (show DifferentiableAt ℝ Prod.fst z from differentiableAt_fst)
      exact h0)
    (by
      intro p z hz
      have hv:=differentiableAt_fderiv_apply_of_contDiffAt (v:=z.1.2)
        (contDiffAt_comp_chart_symm (hg p.2) p.1.val (y:=z.1.1) hz)
      have h0:=hv.comp (f:=Prod.fst) z (show DifferentiableAt ℝ Prod.fst z from differentiableAt_fst)
      exact (show DifferentiableAt ℝ Prod.snd z from differentiableAt_snd).smul h0)
  refine ⟨L,fun x hx u hu i a ↦ ?_⟩
  obtain ⟨y,hy,hxy⟩:=mem_iUnion₂.1 (ht hx)
  rw [mfderiv_eq_fderiv_comp_chart hf y x hxy] at hu ⊢
  rw [mfderiv_eq_fderiv_comp_chart (hg i) y x hxy]
  exact hL (⟨y,hy⟩,i) ((chartAt B y x,mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B y) x u),a)
    ((chartAt B y).map_source hxy) hu
lemma post_mfderiv {P Q: Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f: M → P} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,P) ∞ f)
    (L: P →L[ℝ] Q) (x: M):
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,Q) (L ∘ f) x = L.comp (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,P) f x):=by
  rw [mfderiv_comp x (L.contMDiff.mdifferentiable (by simp: (∞: WithTop ℕ∞) ≠ 0) _)
    (hf.mdifferentiable (by simp) _),mfderiv_eq_fderiv,L.fderiv]
  rfl
lemma jet_project (hs: IsCompact s) (hd: 2 * Module.finrank ℝ B+1 < r)
    {F: Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f: M → F} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,F) ∞ f)
    (hi: ∀ x ∈ s,Injective (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,F) f x)):
    ∃ j: M → E r,ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E r) ∞ j ∧
      ∀ x ∈ s,Injective (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E r) j x):=by
  let e: F ≃L[ℝ] E (Module.finrank ℝ F):=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  have he:=e.toContinuousLinearMap.contMDiff.comp hf
  obtain ⟨L,hL⟩:=avoid_jet hs hd he (g:=fun _: Unit ↦ fun _ ↦ (0: E r))
    (fun _ ↦ contMDiff_const)
  refine ⟨_,L.contMDiff.comp he,fun x hx ↦ ?_⟩
  rw [post_mfderiv he]
  intro u v huv
  by_contra h
  have hn: mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E (Module.finrank ℝ F))
      (e.toContinuousLinearMap ∘ f) x (u - v) ≠ 0:=by
    erw [post_mfderiv hf,map_sub]
    exact sub_ne_zero.mpr fun ee ↦ h (hi x hx (e.injective ee))
  apply hL x hx (u-v) hn () 0
  erw [zero_smul,map_sub,map_sub,sub_eq_zero]
  exact huv
end
theorem jet_exists {d: ℕ} (X: Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ,E d) ∞ X]:
    ∃ j: ℝ × X → D d,ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) ∞ j ∧
      ∀ x,Injective (mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) j (0,x)):=by
  obtain ⟨n,e,he,-,hi⟩:=exists_embedding_euclidean_of_compact (I:=𝓘(ℝ,E d)) (M:=X)
  have hp: ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,ℝ × EuclideanSpace ℝ (Fin n)) ∞
      (fun x: ℝ × X ↦ (x.1,e x.2)):=
    contMDiff_fst.prodMk_space (he.comp contMDiff_snd)
  letI: ChartedSpace (ℝ × E d) (ℝ × X):=prodChartedSpace ℝ ℝ (E d) X
  have hm: IsManifold 𝓘(ℝ,ℝ × E d) ∞ (ℝ × X):=by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) ∞ (ℝ × X))
  have hd: 2 * Module.finrank ℝ (ℝ × E d)+1 < 4*d+4:=by
    simp [Module.finrank_prod,E]
    omega
  have hs:=isCompact_range (show Continuous (fun x: X ↦ ((0: ℝ),x)) by fun_prop)
  have hp': ContMDiff 𝓘(ℝ,ℝ × E d) 𝓘(ℝ,ℝ × EuclideanSpace ℝ (Fin n)) ∞
      (fun x: ℝ × X ↦ (x.1,e x.2)):=by
    rw [modelWithCornersSelf_prod]
    exact hp
  obtain ⟨j,hj,hij⟩:=jet_project hs hd hp' (by
    intro x _ u v huv
    have aux (P: Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
        (L: (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] P):
        mfderiv 𝓘(ℝ,ℝ × E d) 𝓘(ℝ,P) (L ∘ fun y: ℝ × X ↦ (y.1,e y.2)) x u =
        mfderiv 𝓘(ℝ,ℝ × E d) 𝓘(ℝ,P) (L ∘ fun y: ℝ × X ↦ (y.1,e y.2)) x v:=by
      rw [post_mfderiv hp']
      exact congrArg L huv
    have h₁:=aux _ (ContinuousLinearMap.fst ℝ _ _)
    have h₂:=aux _ (ContinuousLinearMap.snd ℝ _ _)
    rw [modelWithCornersSelf_prod] at h₁ h₂
    change mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,ℝ) Prod.fst x u =
      mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,ℝ) Prod.fst x v at h₁
    change mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (e ∘ Prod.snd) x u =
      mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (e ∘ Prod.snd) x v at h₂
    rw [mfderiv_fst] at h₁
    rw [mfderiv_comp x (he.mdifferentiable (by simp) _) mdifferentiableAt_snd,mfderiv_snd] at h₂
    exact Prod.ext h₁ (hi x.2 h₂))
  rw [← modelWithCornersSelf_prod]
  exact ⟨j,hj,fun x ↦ hij _ ⟨x,rfl⟩⟩
end MO362233Gauss
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/PoincareConjecture.poincare_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.lean#L347-L355 (via LTS Wiki)
-- Source: PoincareMT/Proofs/M76/Mathlib/OrthogonalKernelProjection.lean
section
open Set
namespace ContinuousLinearMap
variable {E F: Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem isInvertible_self_comp_adjoint_of_surjective (Q: E →L[ℝ] F)
    (hQ: Function.Surjective Q): (Q.comp (adjoint Q)).IsInvertible:=by
  have hker: (Q.comp (adjoint Q)).ker = ⊥:=by
    rw [ker_self_comp_adjoint,← orthogonal_range,
      LinearMap.range_eq_top.mpr hQ,Submodule.top_orthogonal_eq_bot]
  have hinj: Function.Injective (Q.comp (adjoint Q)):=LinearMap.ker_eq_bot.mp hker
  have hsurj: Function.Surjective (Q.comp (adjoint Q)):=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (Q.comp (adjoint Q)) hker
    (LinearMap.range_eq_top.mpr hsurj),rfl⟩
noncomputable def kernelProjectionFormula (Q: E →L[ℝ] F): E →L[ℝ] E:=
  ContinuousLinearMap.id ℝ E - ((adjoint Q).comp (Q.comp (adjoint Q)).inverse).comp Q
theorem starProjection_ker_eq_formula (Q: E →L[ℝ] F) (hQ: Function.Surjective Q):
    Q.ker.starProjection = Q.kernelProjectionFormula:=by
  have hS:=Q.isInvertible_self_comp_adjoint_of_surjective hQ
  ext x
  change Q.ker.starProjection x = x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change Q (x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = 0
    have he:=hS.self_apply_inverse (Q x)
    change Q ((adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = Q x at he
    rw [map_sub,he,sub_self]
  · intro w hw
    have hw': Q w = 0:=hw
    rw [sub_sub_cancel,adjoint_inner_left,hw',inner_zero_right]
theorem continuousAt_kernelProjectionFormula (Q: E →L[ℝ] F) (hQ: Function.Surjective Q):
    ContinuousAt (kernelProjectionFormula: (E →L[ℝ] F) → E →L[ℝ] E) Q:=by
  have hadj: ContinuousAt (adjoint: (E →L[ℝ] F) → F →L[ℝ] E) Q:=
    adjoint.continuous.continuousAt
  have hS: ContinuousAt (fun R: E →L[ℝ] F => R.comp (adjoint R)) Q:=
    continuousAt_id.clm_comp hadj
  have hinverse: ContinuousAt (inverse: (F →L[ℝ] F) → F →L[ℝ] F)
      (Q.comp (adjoint Q)):=
    (Q.isInvertible_self_comp_adjoint_of_surjective hQ).contDiffAt_map_inverse
      (n:=0) |>.continuousAt
  have hi: ContinuousAt (fun R: E →L[ℝ] F => (R.comp (adjoint R)).inverse) Q:=
    hinverse.comp (f:=fun R: E →L[ℝ] F => R.comp (adjoint R)) hS
  exact continuousAt_const.sub ((hadj.clm_comp hi).clm_comp continuousAt_id)
theorem continuous_kernel_starProjection:
    Continuous (fun Q: {Q: E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection):=by
  have he: (fun Q: {Q: E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection) =
      (fun Q => Q.val.kernelProjectionFormula):=
    funext (fun Q => Q.val.starProjection_ker_eq_formula Q.property)
  rw [he]
  exact continuous_iff_continuousAt.mpr (fun Q =>
    (Q.val.continuousAt_kernelProjectionFormula Q.property).comp
      continuous_subtype_val.continuousAt)
end ContinuousLinearMap
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
section
open ContinuousLinearMap
variable {B F: Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ B] [FiniteDimensional ℝ F]
set_option maxHeartbeats 650000 in
theorem star_range_continuous:
    Continuous (fun Q: {Q: B →L[ℝ] F // Function.Injective Q} ↦
      Q.val.range.starProjection):=by
  have hs (Q: {Q: B →L[ℝ] F // Function.Injective Q}): Surjective (adjoint Q.val):=by
    change Surjective (adjoint Q.val).toLinearMap
    rw [← LinearMap.range_eq_top,← Submodule.orthogonal_eq_bot_iff,orthogonal_range,
      adjoint_adjoint,LinearMap.ker_eq_bot]
    exact Q.2
  have h:=(continuous_kernel_starProjection (E:=F) (F:=B)).comp
    (show Continuous (fun Q: {Q: B →L[ℝ] F // Injective Q} ↦ (⟨adjoint Q.val,hs Q⟩: {Q: F →L[ℝ] B // Surjective Q})) from
      (adjoint.continuous.comp continuous_subtype_val).subtype_mk _)
  have e (Q: {Q: B →L[ℝ] F // Injective Q}):
      Q.val.range.starProjection = ContinuousLinearMap.id ℝ F -
        (adjoint Q.val).ker.starProjection:=by
    have hq:=congrArg (fun W: Submodule ℝ F ↦ W.starProjection)
      (orthogonal_range Q.val)
    rw [← hq,Submodule.starProjection_orthogonal,sub_sub_cancel]
  simp_rw [e]
  exact continuous_const.sub h
end
variable {d: ℕ}
abbrev EC (d: ℕ):=EuclideanSpace ℝ (Fin (4*d+4))
abbrev ec (d: ℕ): D d ≃L[ℝ] EC d:=(EuclideanSpace.equiv _ ℝ).symm
def project (W: Submodule ℝ (D d)): D d →L[ℝ] D d:=
  (ec d).symm.toContinuousLinearMap.comp
    ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection.comp
      (ec d).toContinuousLinearMap)
lemma project_mem (W: Submodule ℝ (D d)) (x: D d): project W x ∈ W:=by
  obtain ⟨y,hy,e⟩:=Submodule.mem_map.1
    ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection_apply_mem (ec d x))
  change ec d y = _ at e
  change (ec d).symm ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection (ec d x)) ∈ W
  rw [← e,ContinuousLinearEquiv.symm_apply_apply]
  exact hy
lemma project_fixes {W: Submodule ℝ (D d)} {x: D d} (hx: x ∈ W):
    project W x = x:=by
  have h: ec d x ∈ W.map (ec d).toLinearEquiv.toLinearMap:=
    Submodule.mem_map.2 ⟨_,hx,rfl⟩
  change (ec d).symm ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection (ec d x)) = _
  rw [Submodule.starProjection_eq_self_iff.2 h,ContinuousLinearEquiv.symm_apply_apply]
def plane (W: Submodule ℝ (D d)): G d:=
  ⟨project W,ContinuousLinearMap.ext (fun x ↦ project_fixes (project_mem W x))⟩
lemma plane_range (W: Submodule ℝ (D d)): range (plane W).val = W:=by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact project_mem _ _
  · intro h
    exact ⟨x,project_fixes (W:=W) h⟩
section
variable {A B: Type} [TopologicalSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B]
set_option maxHeartbeats 650000 in
lemma map_range_basis {U H V: Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T: B →L[ℝ] U) (e: H ≃L[ℝ] B) (u: U ≃L[ℝ] V):
    T.range.map u.toLinearEquiv.toLinearMap =
      (u.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)).range:=by
  ext y
  constructor
  · intro hy
    obtain ⟨w,hw,hw'⟩:=Submodule.mem_map.1 hy
    obtain ⟨z,hz⟩:=LinearMap.mem_range.1 hw
    change T z = w at hz
    change u w = y at hw'
    exact LinearMap.mem_range.2 ⟨e.symm z,show u (T (e (e.symm z))) = y by
      rw [e.apply_symm_apply,hz,hw']⟩
  · intro hy
    obtain ⟨w,hw⟩:=LinearMap.mem_range.1 hy
    exact Submodule.mem_map.2 ⟨T (e w),LinearMap.mem_range.2 ⟨_,rfl⟩,hw⟩
set_option maxHeartbeats 650000 in
lemma star_map_cont {U H V: Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f: A → B →L[ℝ] U} (hf: Continuous f) (hi: ∀ x,Injective (f x))
    (e: H ≃L[ℝ] B) (u: U ≃L[ℝ] V):
    Continuous (fun x ↦ ((f x).range.map u.toLinearEquiv.toLinearMap).starProjection):=by
  let J:=fun x ↦ u.toContinuousLinearMap.comp ((f x).comp e.toContinuousLinearMap)
  have hj: Continuous J:=
    (continuous_const (y:=u.toContinuousLinearMap)).clm_comp
      (hf.clm_comp (continuous_const (y:=e.toContinuousLinearMap)))
  have hJ (x: A): Injective (J x):=u.injective.comp ((hi x).comp e.injective)
  have he (x: A): (f x).range.map u.toLinearEquiv.toLinearMap = (J x).range:=by
    exact map_range_basis (f x) e u
  have hd: Continuous (fun x ↦ (⟨J x,hJ x⟩: {L: H →L[ℝ] V // Injective L})):=
    hj.subtype_mk _
  have hc:=(star_range_continuous (B:=H) (F:=V)).comp hd
  refine hc.congr fun x ↦ ?_
  exact congrArg (fun W: Submodule ℝ V ↦ W.starProjection) (he x).symm
set_option maxHeartbeats 650000 in
lemma cont_plane {f: A → B →L[ℝ] D d} (hf: Continuous f) (hi: ∀ x,Injective (f x)):
    Continuous (fun x ↦ plane (d:=d) (f x).range):=by
  let H:=EuclideanSpace ℝ (Fin (Module.finrank ℝ B))
  let e: H ≃L[ℝ] B:=ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  have hc:=star_map_cont hf hi e (ec d)
  have ht:=(continuous_const (y:=(ec d).symm.toContinuousLinearMap)).clm_comp
    (hc.clm_comp (continuous_const (y:=(ec d).toContinuousLinearMap)))
  exact ht.subtype_mk _
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
section
variable {A B M: Type} [TopologicalSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M] {d: ℕ}
omit [FiniteDimensional ℝ B] in
lemma fderiv_cont {f: M → D d} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (p: M) {x: A → M} (hx: Continuous x) (hs: ∀ a,x a ∈ (chartAt B p).source):
    Continuous fun a ↦ fderiv ℝ (f ∘ (chartAt B p).symm) (chartAt B p (x a)):=by
  have hc:=(chartAt B p).continuousOn.comp_continuous hx hs
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  exact ((contDiffAt_comp_chart_symm hf p ((chartAt B p).map_source (hs a))).fderiv_right
    (m:=(1: ℕ∞)) (by norm_cast)).continuousAt.comp (f:=(chartAt B p) ∘ x) hc.continuousAt
abbrev jet (B: Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    {N: Type} [TopologicalSpace N] [ChartedSpace B N] (f: N → D d) (x: N):
    TangentSpace 𝓘(ℝ,B) x →L[ℝ] D d:=
  mfderiv 𝓘(ℝ,B) 𝓘(ℝ,D d) f x
theorem plane_linear {f g: M → D d} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (hg: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ g)
    {x: A → M} (hx: Continuous x) {u v: A → ℝ} (hu: Continuous u) (hv: Continuous v)
    (hi: ∀ a,Injective (u a • jet B f (x a) +
      v a • jet B g (x a))):
    Continuous (fun a ↦ plane (u a • jet B f (x a) +
      v a • jet B g (x a)).range):=by
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  let p:=x b
  let U:=x ⁻¹' (chartAt B p).source
  have hU: U ∈ 𝓝 b:=
    ((chartAt B p).open_source.preimage hx).mem_nhds (mem_chart_source B p)
  refine ContinuousOn.continuousAt ?_ hU
  rw [continuousOn_iff_continuous_domRestrict]
  let T (a: U):=u a • fderiv ℝ (f ∘ (chartAt B p).symm) (chartAt B p (x a)) +
    v a • fderiv ℝ (g ∘ (chartAt B p).symm) (chartAt B p (x a))
  have hx': Continuous (fun a: U ↦ x a):=hx.comp continuous_subtype_val
  have hs (a: U): x a ∈ (chartAt B p).source:=a.prop
  have hT: Continuous T:=
    ((hu.comp continuous_subtype_val).smul (fderiv_cont hf p hx' hs)).add
      ((hv.comp continuous_subtype_val).smul (fderiv_cont hg p hx' hs))
  have he (a: U): u a • jet B f (x a) +
      v a • jet B g (x a) =
      (T a).comp (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B p) (x a)):=by
    unfold jet
    rw [mfderiv_eq_fderiv_comp_chart hf p _ (hs a),mfderiv_eq_fderiv_comp_chart hg p _ (hs a)]
    rfl
  have hi' (a: U): Injective (T a):=by
    have he':=hi a
    rw [he a] at he'
    intro z w h
    obtain ⟨y,rfl⟩:=(mfderiv_chartAt_bijective p _ (hs a)).2 z
    obtain ⟨q,rfl⟩:=(mfderiv_chartAt_bijective p _ (hs a)).2 w
    rw [he' h]
  refine (cont_plane hT hi').congr fun a ↦ ?_
  dsimp only [domRestrict]
  rw [he a]
  congr 1
  symm
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩:=(mfderiv_chartAt_bijective p _ (hs a)).2 z
    exact ⟨y,rfl⟩
theorem plane_cont {f: M → D d} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    {x: A → M} (hx: Continuous x)
    (hi: ∀ a,Injective (jet B f (x a))):
    Continuous (fun a ↦ plane (jet B f (x a)).range):=by
  simpa using plane_linear hf hf hx (continuous_const (y:=(1:ℝ))) (continuous_const (y:=(0:ℝ)))
    (fun a ↦ by simpa using hi a)
end
section
variable {A B M: Type} [TopologicalSpace A] {d: ℕ}
variable [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M]
end
section
variable {d: ℕ} {X: Type} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ,E d) ∞ X]
theorem realized_exists [T2Space X]: ∃ g: C(X,G d),Realized g:=by
  obtain ⟨j,hj,hij⟩:=jet_exists (d:=d) X
  let: ChartedSpace (ℝ × E d) (ℝ × X):=prodChartedSpace ℝ ℝ (E d) X
  have hm: IsManifold 𝓘(ℝ,ℝ × E d) ∞ (ℝ × X):=by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) ∞ (ℝ × X))
  unfold Realized
  rw [← modelWithCornersSelf_prod] at hj hij ⊢
  have hc:=plane_cont hj (show Continuous (fun x: X ↦ ((0:ℝ),x)) by fun_prop) hij
  exact ⟨⟨_,hc⟩,j,hj,fun x ↦ ⟨hij x,plane_range _⟩⟩
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B C: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
def Up (f: A → A) (x: A): Prop:=
  ContDiffAt ℝ ∞ f x ∧ 0 < (fderiv ℝ f x).det
variable {x: A} {f g: A → A}
lemma Up.congr (h: Up f x) (e: g =ᶠ[𝓝 x] f): Up g x:=
  ⟨h.1.congr_of_eventuallyEq e,by rw [e.fderiv_eq]; exact h.2⟩
lemma Up.id (x: A): Up (fun a ↦ a) x:=by
  refine ⟨contDiffAt_id,?_⟩
  change 0 < LinearMap.det (fderiv ℝ _root_.id x).toLinearMap
  rw [fderiv_id]
  change 0 < LinearMap.det (LinearMap.id: A →ₗ[ℝ] A)
  simp
lemma Up.diff (h: Up f x): DifferentiableAt ℝ f x:=h.1.differentiableAt (by simp)
lemma Up.comp (h: Up g (f x)) (hf: Up f x): Up (g ∘ f) x:=by
  refine ⟨h.1.comp x hf.1,?_⟩
  rw [fderiv_comp _ h.diff hf.diff]
  change 0 < LinearMap.det ((fderiv ℝ g (f x)).toLinearMap.comp (fderiv ℝ f x).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos h.2 hf.2
lemma Up.trans (h: Up f x) {y: A} (hg: Up g y) (e: f x = y): Up (g ∘ f) x:=
  (e.symm ▸ hg: Up g (f x)).comp h
lemma Up.prod [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {k: B → B} {y: B} (h: Up f x) (hk: Up k y):
    Up (Prod.map f k) (x,y):=by
  refine ⟨h.1.prodMap hk.1,?_⟩
  have d:=HasFDerivAt.prodMap (x,y) h.diff.hasFDerivAt hk.diff.hasFDerivAt
  rw [d.fderiv]
  change 0 < LinearMap.det ((fderiv ℝ f x).toLinearMap.prodMap (fderiv ℝ k y).toLinearMap)
  rw [LinearMap.det_prodMap]
  exact mul_pos h.2 hk.2
lemma Up.model (h: Up f x) (L: A ≃L[ℝ] B):
    Up (L ∘ f ∘ L.symm) (L x):=by
  have hf: Up f (L.symm (L x)):=by simpa using h
  refine ⟨L.contDiff.contDiffAt.comp _ (hf.1.comp _ L.symm.contDiff.contDiffAt),?_⟩
  rw [(L.hasFDerivAt.comp _ (hf.diff.hasFDerivAt.comp (L x) L.symm.hasFDerivAt)).fderiv]
  let P:=(fderiv ℝ f (L.symm (L x))).toLinearMap
  change 0 < LinearMap.det (L.toLinearEquiv.toLinearMap.comp
    (P.comp L.toLinearEquiv.symm.toLinearMap))
  rw [LinearMap.det_conj]
  exact hf.2
def Shift (a b: OpenPartialHomeomorph X A) (p: X): Prop:=
  Up (b ∘ a.symm) (a p)
variable {a b c: OpenPartialHomeomorph X A} {p: X}
lemma Shift.refl (ha: p ∈ a.source): Shift a a p:=
  (Up.id _).congr (a.eventually_right_inverse (a.map_source ha))
lemma Shift.trans (ha: p ∈ a.source) (hb: p ∈ b.source)
    (h: Shift a b p) (h': Shift b c p): Shift a c p:=by
  have e:=(show Up _ _ from h).trans h' (by simp [a.left_inv ha])
  refine e.congr ?_
  have h1:=a.continuousAt_symm (a.map_source ha)
  rw [ContinuousAt,a.left_inv ha] at h1
  filter_upwards [h1.eventually (b.eventually_left_inverse hb)] with u hu
  simp [hu]
lemma Shift.prod [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {u v: OpenPartialHomeomorph Y B} {q: Y} (h: Shift a b p) (h': Shift u v q):
    Shift (a.prod u) (b.prod v) (p,q):=Up.prod h h'
lemma Shift.model (h: Shift a b p) (L: A ≃L[ℝ] B):
    Shift (a.transHomeomorph L.toHomeomorph) (b.transHomeomorph L.toHomeomorph) p:=
  Up.model h L
structure AtlasF (X A: Type) [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A] where
  e: X → OpenPartialHomeomorph X A
  mem: ∀ p,p ∈ (e p).source
  shift: ∀ i j p,p ∈ (e i).source → p ∈ (e j).source → Shift (e i) (e j) p
namespace AtlasF
variable (P: AtlasF X A)
abbrev chart: ChartedSpace A X:=⟨range P.e,P.e,P.mem,fun _ ↦ mem_range_self _⟩
theorem mfd: letI:=P.chart; IsManifold 𝓘(ℝ,A) ∞ X:=by
  let:=P.chart
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ x hx
  have hx₁: x ∈ (P.e i).target:=hx.1.1
  have hx₂: (P.e i).symm x ∈ (P.e j).source:=hx.1.2
  have h:=(P.shift i j _ ((P.e i).map_target hx₁) hx₂).1
  rw [(P.e i).right_inv hx₁] at h
  exact h.contDiffWithinAt
lemma pos {d: ℕ} (P: AtlasF X (E d)): letI:=P.chart; PositiveAtlas d X:=by
  let:=P.chart
  exact fun a b x hx hy ↦ (P.shift a b x hx hy).2
def model (L: A ≃L[ℝ] B): AtlasF X B where
  e x:=(P.e x).transHomeomorph L.toHomeomorph
  mem:=P.mem
  shift i j p hi hj:=(P.shift i j p hi hj).model L
def prod [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (Q: AtlasF Y B):
    AtlasF (X × Y) (A × B) where
  e p:=(P.e p.1).prod (Q.e p.2)
  mem p:=⟨P.mem p.1,Q.mem p.2⟩
  shift i j p hi hj:=
    (P.shift i.1 j.1 p.1 hi.1 hj.1).prod (Q.shift i.2 j.2 p.2 hi.2 hj.2)
def flat (A: Type) [NormedAddCommGroup A] [NormedSpace ℝ A]: AtlasF A A where
  e _:=OpenPartialHomeomorph.refl _
  mem _:=trivial
  shift _ _ p _ _:=Up.id p
def Mate (a: OpenPartialHomeomorph X A) (p: X): Prop:=
  Shift a (P.e p) p ∧ Shift (P.e p) a p
lemma mate_e (i: X) (h: p ∈ (P.e i).source): P.Mate (P.e i) p:=
  ⟨P.shift _ _ _ h (P.mem p),P.shift _ _ _ (P.mem p) h⟩
variable {P}
lemma Mate.shift (h: P.Mate a p) (h': P.Mate b p) (ha: p ∈ a.source):
    Shift a b p:=Shift.trans ha (P.mem p) h.1 h'.2
lemma Mate.prod [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {Q: AtlasF Y B} {b: OpenPartialHomeomorph Y B} {q: Y}
    (h: P.Mate a p) (h': Q.Mate b q): (P.prod Q).Mate (a.prod b) (p,q):=
  ⟨h.1.prod h'.1,h.2.prod h'.2⟩
lemma Mate.model (h: P.Mate a p) (L: A ≃L[ℝ] B):
    (P.model L).Mate (a.transHomeomorph L.toHomeomorph) p:=
  ⟨h.1.model L,h.2.model L⟩
variable (P)
def Smooth (f: X → B) (x: X): Prop:=ContDiffAt ℝ ∞ (f ∘ (P.e x).symm) (P.e x x)
lemma smooth_iff (f: X → B) (x: X):
    let:=P.chart
    P.Smooth f x ↔ ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f x:=by
  let:=P.chart
  let:=P.mfd
  constructor
  · intro h
    have h':=contMDiffAt_iff_contDiffAt.mpr h
    have k:=(contMDiffOn_chart (I:=𝓘(ℝ,A)) (n:=∞) (x:=x)).contMDiffAt
      ((P.e x).open_source.mem_nhds (P.mem x))
    exact (h'.comp x k).congr_of_eventuallyEq
      (((P.e x).eventually_left_inverse (P.mem x)).mono fun y hy ↦ (congrArg f hy).symm)
  · intro h
    have k:=(contMDiffOn_chart_symm (I:=𝓘(ℝ,A)) (n:=∞) (x:=x)).contMDiffAt
      ((P.e x).open_target.mem_nhds ((P.e x).map_source (P.mem x)))
    exact contMDiffAt_iff_contDiffAt.mp (h.comp_of_eq k ((P.e x).left_inv (P.mem x)))
end AtlasF
lemma shear_det (u: A →ₗ[ℝ] B):
    LinearMap.det ((LinearEquiv.refl ℝ A).skewProd
      (LinearEquiv.refl ℝ B) u).toLinearMap = 1:=by
  let S:=(LinearEquiv.refl ℝ A).skewProd (LinearEquiv.refl ℝ B) u
  let R:=(LinearEquiv.refl ℝ A).prodCongr
    (LinearEquiv.smulOfUnit (M:=B) (Units.mk0 (2:ℝ) (by norm_num)))
  have e: R.toLinearMap.comp S.toLinearMap =
      (S.toLinearMap.comp S.toLinearMap).comp R.toLinearMap:=by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change (x,(2:ℝ) • (y + u x)) = (x,(2:ℝ) • y + u x + u x)
    simp [two_smul]
    abel
  have h:=congrArg LinearMap.det e
  rw [LinearMap.det_comp,LinearMap.det_comp,LinearMap.det_comp,mul_comm] at h
  exact (mul_right_cancel₀ S.isUnit_det'.ne_zero
    ((mul_right_cancel₀ R.isUnit_det'.ne_zero h).symm.trans (one_mul _).symm)).trans rfl
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
lemma block_det (L: A × B →L[ℝ] A × B) (h: ∀ x,(L x).1 = x.1):
    L.det = ((ContinuousLinearMap.snd ℝ A B).comp
      (L.comp (ContinuousLinearMap.inr ℝ A B))).det:=by
  let u:=(LinearMap.snd ℝ A B).comp (L.toLinearMap.comp (LinearMap.inl ℝ A B))
  let v:=(LinearMap.snd ℝ A B).comp (L.toLinearMap.comp (LinearMap.inr ℝ A B))
  let S:=(LinearEquiv.refl ℝ A).skewProd (LinearEquiv.refl ℝ B) u
  have e: L.toLinearMap = S.toLinearMap.comp ((LinearMap.id: A →ₗ[ℝ] A).prodMap v):=by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    apply Prod.ext
    · exact h (x,y)
    · change (L (x,y)).2 = (L (0,y)).2 + (L (x,0)).2
      rw [← Prod.snd_add,← map_add]
      simp
  change LinearMap.det L.toLinearMap = LinearMap.det v
  rw [e,LinearMap.det_comp,shear_det,LinearMap.det_prodMap,LinearMap.det_id,one_mul,one_mul]
lemma slice_up {F: A × B → A × B} {p: A × B}
    (hf: ContDiffAt ℝ ∞ F p) (he: ∀ᶠ x in 𝓝 p,(F x).1 = x.1):
    Up F p ↔ Up (fun b ↦ (F (p.1,b)).2) p.2:=by
  have d:=(hf.differentiableAt (by simp)).hasFDerivAt
  have he': (fun x ↦ (F x).1) =ᶠ[𝓝 p] Prod.fst:=he
  have h:=(d.fst.congr_of_eventuallyEq he'.symm).unique hasFDerivAt_fst
  have d':=hasFDerivAt_prodMk_right (𝕜:=ℝ) p.1 p.2
  have r:=(HasFDerivAt.comp p.2 (g:=F) (f:=fun b ↦ (p.1,b)) d d').snd
  have h': ContDiffAt ℝ ∞ (fun b ↦ (F (p.1,b)).2) p.2:=
    (hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).snd
  have e: ∀ x,(fderiv ℝ F p x).1 = x.1:=fun x ↦ DFunLike.congr_fun h x
  simp only [Up,hf,h',true_and,block_det _ e]
  erw [r.fderiv]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open Module
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B F G' H K U W: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
def AtlasF.der (P: AtlasF X A) (f: X → F) (x: X):=
  fderiv ℝ (f ∘ (P.e x).symm) (P.e x x)
structure Stable (P: AtlasF X A) (f: X → F) (U: Type) [NormedAddCommGroup U]
    [NormedSpace ℝ U] (S: X → Set H) where
  sm: ∀ x,P.Smooth f x
  op: X → F × U →L[ℝ] H
  ct: Continuous op
  onto: ∀ x,BijOn (fun z: A × U ↦ op x (P.der f x z.1,z.2)) univ (S x)
variable {P: AtlasF X A} {f: X → F} {S: X → Set H}
  {Q: AtlasF Y B} {g: Y → G'} {R: Y → Set K}
lemma AtlasF.Smooth.has {x: X} (h: P.Smooth f x):
    HasFDerivAt (f ∘ (P.e x).symm) (P.der f x) (P.e x x):=
  (ContDiffAt.differentiableAt h (by simp)).hasFDerivAt
lemma AtlasF.der_model (L: A ≃L[ℝ] B) {x: X} (h: P.Smooth f x):
    (P.model L).der f x = P.der f x ∘L L.symm.toContinuousLinearMap:=by
  have hg: HasFDerivAt (f ∘ (P.e x).symm) (P.der f x) (L.symm (L (P.e x x))):=by
    simpa using h.has
  exact (hg.comp _ L.symm.hasFDerivAt).fderiv
def Stable.model (h: Stable P f U S) (L: A ≃L[ℝ] B):
    Stable (P.model L) f U S where
  sm x:=by
    have he: ContDiffAt ℝ ∞ (f ∘ (P.e x).symm) (L.symm (L (P.e x x))):=by
      rw [L.symm_apply_apply]; exact h.sm x
    exact he.comp _ L.symm.contDiff.contDiffAt
  op:=h.op
  ct:=h.ct
  onto x:=by
    rw [AtlasF.der_model L (h.sm x)]
    exact (h.onto x).comp (bijOn_univ.mpr
      (L.symm.prodCongr (ContinuousLinearEquiv.refl ℝ U)).bijective)
def AtlasF.swapH (P: AtlasF X A) (e: Y ≃ₜ X): AtlasF Y A where
  e y:=e.toOpenPartialHomeomorph.trans (P.e (e y))
  mem y:=⟨trivial,P.mem _⟩
  shift u v y hu hv:=by
    change Up (fun a ↦ P.e (e v) (e (e.symm ((P.e (e u)).symm a)))) (P.e (e u) (e y))
    simp only [Homeomorph.apply_symm_apply]
    exact P.shift (e u) (e v) (e y) hu.2 hv.2
lemma AtlasF.der_swapH (P: AtlasF X A) (e: Y ≃ₜ X) (f: X → F) (y: Y):
    (P.swapH e).der (f ∘ e) y = P.der f (e y):=by
  change fderiv ℝ (fun a ↦ f (e (e.symm ((P.e (e y)).symm a)))) (P.e (e y) (e y)) = _
  simp only [Homeomorph.apply_symm_apply,AtlasF.der,comp_def]
def Stable.swapH (h: Stable P f U S) (e: Y ≃ₜ X):
    Stable (P.swapH e) (f ∘ e) U (S ∘ e) where
  sm y:=by
    change ContDiffAt ℝ ∞ (fun a ↦ f (e (e.symm ((P.e (e y)).symm a)))) (P.e (e y) (e y))
    simp only [Homeomorph.apply_symm_apply]
    exact h.sm _
  op:=h.op ∘ e
  ct:=h.ct.comp e.continuous
  onto y:=by rw [AtlasF.der_swapH]; exact h.onto _
def Stable.post (h: Stable P f U S) (L: H ≃L[ℝ] K) {R: X → Set K}
    (he: ∀ x,BijOn L (S x) (R x)): Stable P f U R where
  sm:=h.sm
  op x:=L.toContinuousLinearMap ∘L h.op x
  ct:=continuous_const.clm_comp h.ct
  onto x:=(he x).comp (h.onto x)
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
lemma AtlasF.der_prod {x: X} {y: Y} (hf: P.Smooth f x) (hg: Q.Smooth g y):
    (P.prod Q).der (Prod.map f g) (x,y) = (P.der f x).prodMap (Q.der g y):=
  (HasFDerivAt.prodMap (P.e x x,Q.e y y) hf.has hg.has).fderiv
def Stable.prod (h: Stable P f U S) (l: Stable Q g W R):
    Stable (P.prod Q) (Prod.map f g) (U × W) (fun x ↦ S x.1 ×ˢ R x.2) where
  sm x:=ContDiffAt.prodMap (x:=P.e x.1 x.1) (y:=Q.e x.2 x.2) (h.sm x.1) (l.sm x.2)
  op x:=((h.op x.1).prodMap (l.op x.2)) ∘L
    (ContinuousLinearEquiv.prodProdProdComm ℝ F G' U W).toContinuousLinearMap
  ct:=((ContinuousLinearMap.prodMapL ℝ (F × U) H (G' × W) K).continuous.comp
    ((h.ct.comp continuous_fst).prodMk (l.ct.comp continuous_snd))).clm_comp continuous_const
  onto:=by
    rintro ⟨x,y⟩
    dsimp only
    rw [AtlasF.der_prod (h.sm x) (l.sm y)]
    have z:=(h.onto x).prodMap (l.onto y)
    rw [univ_prod_univ] at z
    exact z.comp (bijOn_univ.mpr (ContinuousLinearEquiv.prodProdProdComm ℝ A B U W).bijective)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f2fd5d742169390ac37addafdde3cedd5df2ee2/proofs/OeisA217785.conjecture_4.R1.H1.R1.H2.R1.H1.lean#L1945-L2007 (via LTS Wiki)
lemma linearMap_det_pi_hetero {F: Type*} [Field F] {ι: Type*} [Fintype ι]
    (M: ι → Type*) [∀ i,AddCommGroup (M i)] [∀ i,Module F (M i)]
    [∀ i,FiniteDimensional F (M i)] (f: ∀ i,M i →ₗ[F] M i):
    LinearMap.det (LinearMap.pi fun i => (f i).comp (LinearMap.proj (R:=F) (φ:=M) i)) =
      ∏ i: ι,LinearMap.det (f i):=by
  classical
  suffices hfin: ∀ s: Finset ι,
      LinearMap.det (LinearMap.pi fun i: s => (f i.1).comp (LinearMap.proj (R:=F) (φ:=fun j: s => M j.1) i)) =
        ∏ i ∈ s,LinearMap.det (f i) by
    let e: (∀ i: (Finset.univ: Finset ι),M i.1) ≃ₗ[F] (∀ i: ι,M i):=
      { toFun:=fun x i => x ⟨i,Finset.mem_univ i⟩
        invFun:=fun x i => x i.1
        map_add':=fun _ _ => rfl
        map_smul':=fun _ _ => rfl
        left_inv:=fun _ => rfl
        right_inv:=fun _ => rfl }
    have hconj:=LinearMap.det_conj
      (LinearMap.pi fun i: (Finset.univ: Finset ι) =>
        (f i.1).comp (LinearMap.proj (R:=F) (φ:=fun j: (Finset.univ: Finset ι) => M j.1) i)) e
    have heq: e.conj (LinearMap.pi fun i: (Finset.univ: Finset ι) =>
        (f i.1).comp (LinearMap.proj (R:=F) (φ:=fun j: (Finset.univ: Finset ι) => M j.1) i)) =
        LinearMap.pi fun i: ι => (f i).comp (LinearMap.proj (R:=F) (φ:=M) i):=by
      ext x i; rfl
    exact (congrArg LinearMap.det heq.symm).trans (hconj.trans (hfin Finset.univ))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have: Subsingleton (∀ i: (∅: Finset ι),M i.1):=
      ⟨fun a b => funext fun ⟨_,hi⟩ => absurd hi (Finset.notMem_empty _)⟩
    exact LinearMap.det_eq_one_of_subsingleton _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    let e: (M a × (∀ i: s,M i.1)) ≃ₗ[F] (∀ i: (insert a s: Finset ι),M i.1):=
      { toFun:=fun p i =>
          if h: i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1,(Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun:=fun x =>
          (x ⟨a,Finset.mem_insert_self a s⟩,
           fun i => x ⟨i.1,Finset.mem_insert_of_mem i.2⟩)
        map_add':=fun p q => by
          ext ⟨i,hi⟩; simp only [Pi.add_apply]; split_ifs with h <;> first | (subst h; rfl) | rfl
        map_smul':=fun c p => by
          ext ⟨i,hi⟩; simp only [Pi.smul_apply,RingHom.id_apply]; split_ifs with h <;> first | (subst h; rfl) | rfl
        left_inv:=fun ⟨x,y⟩ => by
          refine Prod.ext (dif_pos rfl) ?_
          funext ⟨i,hi⟩
          have hne: i ≠ a:=fun h => ha (h ▸ hi)
          exact dif_neg hne
        right_inv:=fun x => by
          funext ⟨i,hi⟩
          dsimp only
          split_ifs with h <;> first | (subst h; rfl) | rfl }
    let g_s:=LinearMap.pi fun i: s => (f i.1).comp (LinearMap.proj (R:=F) (φ:=fun j: s => M j.1) i)
    have heq: e.toLinearMap.comp (((f a).prodMap g_s).comp e.symm.toLinearMap) =
        LinearMap.pi fun i: (insert a s: Finset ι) =>
          (f i.1).comp (LinearMap.proj (R:=F) (φ:=fun j: (insert a s: Finset ι) => M j.1) i):=by
      apply LinearMap.ext; intro x; funext ⟨i,hi⟩
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearMap.prodMap_apply,LinearMap.pi_apply,LinearMap.proj_apply,e,g_s,
        LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.coe_symm_mk]
      split_ifs with h <;> first | (subst h; rfl) | rfl
    rw [← heq,LinearMap.det_conj,LinearMap.det_prodMap,ih]
section
variable {ι: Type} [Fintype ι] {X A F H U: ι → Type}
  [∀ i,TopologicalSpace (X i)]
  [∀ i,NormedAddCommGroup (A i)] [∀ i,NormedSpace ℝ (A i)]
  [∀ i,NormedAddCommGroup (F i)] [∀ i,NormedSpace ℝ (F i)]
  [∀ i,NormedAddCommGroup (U i)] [∀ i,NormedSpace ℝ (U i)]
  [∀ i,NormedAddCommGroup (H i)] [∀ i,NormedSpace ℝ (H i)]
  [∀ i,FiniteDimensional ℝ (A i)]
lemma piFD {f: ∀ i,A i → F i} {x: ∀ i,A i}
    (hf: ∀ i,ContDiffAt ℝ ∞ (f i) (x i)):
    ContDiffAt ℝ ∞ (fun y: ∀ i,A i ↦ fun i ↦ f i (y i)) x ∧
    HasFDerivAt (fun y: ∀ i,A i ↦ fun i ↦ f i (y i))
      (ContinuousLinearMap.pi fun i ↦ fderiv ℝ (f i) (x i) ∘L
        ContinuousLinearMap.proj i) x:=by
  refine ⟨contDiffAt_pi.mpr fun i ↦ ?_,hasFDerivAt_pi.mpr fun i ↦ ?_⟩
  · exact (hf i).comp x (ContinuousLinearMap.proj (R:=ℝ) (φ:=A) i).contDiff.contDiffAt
  · exact ((hf i).differentiableAt (by simp)).hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=A) i).hasFDerivAt
def AtlasF.all (P: ∀ i,AtlasF (X i) (A i)): AtlasF (∀ i,X i) (∀ i,A i) where
  e x:=OpenPartialHomeomorph.pi fun i ↦ (P i).e (x i)
  mem x i _:=(P i).mem (x i)
  shift x y z hx hy:=by
    let f:=fun i ↦ (P i).e (y i) ∘ ((P i).e (x i)).symm
    let w:=fun i ↦ (P i).e (x i) (z i)
    have k (i): Up (f i) (w i):=(P i).shift _ _ _ (hx i trivial) (hy i trivial)
    obtain ⟨hs,hd⟩:=piFD (f:=f) (x:=w) fun i ↦ (k i).1
    refine ⟨hs,?_⟩
    change 0 < (fderiv ℝ (fun a: ∀ i,A i ↦ fun i ↦ f i (a i)) w).det
    rw [hd.fderiv]
    change 0 < LinearMap.det (LinearMap.pi fun i ↦
      (fderiv ℝ (f i) (w i)).toLinearMap.comp (LinearMap.proj i))
    rw [linearMap_det_pi_hetero]
    exact Finset.prod_pos fun i _ ↦ (k i).2
variable [∀ i,FiniteDimensional ℝ (U i)] [∀ i,FiniteDimensional ℝ (F i)]
def Stable.all {P: ∀ i,AtlasF (X i) (A i)} {f: ∀ i,X i → F i}
    {S: ∀ i,X i → Set (H i)} (h: ∀ i,Stable (P i) (f i) (U i) (S i)):
    Stable (AtlasF.all P) (fun x i ↦ f i (x i)) (∀ i,U i)
      (fun x ↦ {z: ∀ i,H i | ∀ i,z i ∈ S i (x i)}) where
  sm x:=(piFD (f:=fun i ↦ f i ∘ ((P i).e (x i)).symm)
    (x:=fun i ↦ (P i).e (x i) (x i)) (fun i ↦ (h i).sm (x i))).1
  op x:=ContinuousLinearMap.pi fun i ↦ (h i).op (x i) ∘L
    (((ContinuousLinearMap.proj i) ∘L ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _))
  ct:=continuous_clm_apply.mpr fun v ↦ continuous_pi fun i ↦
    ((h i).ct.comp (continuous_apply i)).clm_apply
      (continuous_const (y:=(v.1 i,v.2 i)))
  onto x:=by
    have hd:=(piFD (f:=fun i ↦ f i ∘ ((P i).e (x i)).symm)
      (x:=fun i ↦ (P i).e (x i) (x i)) (fun i ↦ (h i).sm (x i))).2
    let g (i) (a: A i × U i):=(h i).op (x i) ((P i).der (f i) (x i) a.1,a.2)
    have hg (i): BijOn (g i) univ (S i (x i)):=(h i).onto (x i)
    have e: (AtlasF.all P).der (fun x i ↦ f i (x i)) x = _:=hd.fderiv
    rw [e]
    change BijOn (fun z: (∀ i,A i) × (∀ i,U i) ↦ fun i ↦ g i (z.1 i,z.2 i)) _ _
    refine ⟨fun z _ i ↦ (hg i).mapsTo trivial,?_,?_⟩
    · intro a _ b _ h
      have eq (i): (a.1 i,a.2 i) = (b.1 i,b.2 i):=
        (hg i).injOn trivial trivial (congrFun h i)
      exact Prod.ext (funext fun i ↦ (Prod.mk.inj (eq i)).1)
        (funext fun i ↦ (Prod.mk.inj (eq i)).2)
    · intro y hy
      choose t _ ht using fun i ↦ (hg i).surjOn (hy i)
      exact ⟨(fun i ↦ (t i).1,fun i ↦ (t i).2),trivial,funext ht⟩
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B C: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
lemma back_mono {a: OpenPartialHomeomorph X Y} {x: X} (h: x ∈ a.source)
    {s: Set X} (hs: s ∈ 𝓝 x): ∀ᶠ y in 𝓝 (a x),a.symm y ∈ s:=by
  apply (a.continuousAt_symm (a.map_source h)).eventually
  rwa [a.left_inv h]
lemma back_tendsto {a: OpenPartialHomeomorph X Y} {x: X} (h: x ∈ a.source):
    Tendsto a.symm (𝓝 (a x)) (𝓝 x):=by
  simpa [ContinuousAt,a.left_inv h] using a.continuousAt_symm (a.map_source h)
abbrev Level (U: Set X) (F: X → A):={x: X // x ∈ U ∧ F x = 0}
structure Adapted (P: AtlasF X (A × B)) (U: Set X) (F: X → A) (p: Level U F)
    extends OpenPartialHomeomorph X (A × B) where
  mem: p.val ∈ source
  loc: source ⊆ U
  eq: ∀ x ∈ source,(toFun x).1 = F x
  mate: ∀ x ∈ source,P.Mate toOpenPartialHomeomorph x
variable {U: Set X} {F: X → A} {P: AtlasF X (A × B)} {p q: Level U F}
namespace Adapted
variable (a: Adapted P U F p)
lemma at_zero {x: Level U F} (hx: x.val ∈ a.source): (a.toFun x).1 = 0:=
  (a.eq _ hx).trans x.property.2
lemma inv_mem {y: B} (hy: ((0:A),y) ∈ a.target):
    a.invFun (0,y) ∈ U ∧ F (a.invFun (0,y)) = 0:=
  ⟨a.loc (a.map_target hy),(a.eq _ (a.map_target hy)).symm.trans
    (congrArg Prod.fst (a.right_inv hy))⟩
open Classical in
def inv (y: B): Level U F:=
  if hy: ((0:A),y) ∈ a.target then ⟨_,a.inv_mem hy⟩ else p
lemma val_inv {y: B} (hy: ((0:A),y) ∈ a.target):
    (a.inv y).val = a.invFun (0,y):=by simp [inv,hy]
def slice: OpenPartialHomeomorph (Level U F) B where
  source:=Subtype.val ⁻¹' a.source
  target:=(fun y: B ↦ ((0:A),y)) ⁻¹' a.target
  toFun x:=(a.toFun x).2
  invFun:=a.inv
  map_source' x hx:=by
    change (0,(a.toFun x).2) ∈ a.target
    rw [show (0,(a.toFun x).2) = a.toFun x from Prod.ext (a.at_zero (x:=x) hx).symm rfl]
    exact a.map_source hx
  map_target' y hy:=by
    change (a.inv y).val ∈ a.source
    rw [a.val_inv hy]
    exact a.map_target hy
  left_inv' x hx:=by
    have e: (0,(a.toFun x).2) = a.toFun x:=Prod.ext (a.at_zero (x:=x) hx).symm rfl
    apply Subtype.ext
    rw [a.val_inv (e.symm ▸ a.map_source hx: (0,(a.toFun x).2) ∈ a.target),e]
    exact a.left_inv hx
  right_inv' y hy:=by
    change (a.toFun (a.inv y).val).2 = y
    rw [a.val_inv hy]
    exact congrArg Prod.snd (a.right_inv hy)
  open_source:=a.open_source.preimage continuous_subtype_val
  open_target:=a.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun:=(a.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h ↦ h)).snd
  continuousOn_invFun:=by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (a.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h ↦ h)).congr
    exact fun _ hy ↦ a.val_inv hy
lemma slice_mem: p ∈ a.slice.source:=a.mem
lemma pair {x: Level U F} (hx: x ∈ a.slice.source):
    a.toFun x = (0,a.slice x):=Prod.ext (a.at_zero (x:=x) hx) rfl
lemma val_symm {y: B} (hy: y ∈ a.slice.target):
    (a.slice.symm y).val = a.invFun (0,y):=a.val_inv hy
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
lemma shift (b: Adapted P U F q) {x: Level U F}
    (hx: x ∈ a.slice.source) (hx': x ∈ b.slice.source): Shift a.slice b.slice x:=by
  let e:=a.toOpenPartialHomeomorph
  let f:=b.toOpenPartialHomeomorph
  have h: Up (f ∘ e.symm) (e x):=(a.mate _ hx).shift (b.mate _ hx') hx
  have r: ∀ᶠ z in 𝓝 (e x),(f (e.symm z)).1 = z.1:=by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),
      back_mono (a:=e) (x:=x.val) hx (f.open_source.mem_nhds hx')] with z hz hz'
    exact ((b.eq _ hz').trans (a.eq _ (e.map_target hz)).symm).trans
      (congrArg Prod.fst (e.right_inv hz))
  have k:=(slice_up h.1 r).mp h
  rw [show e x = (0,a.slice x) from a.pair hx] at k
  apply k.congr
  filter_upwards [a.slice.open_target.mem_nhds (a.slice.map_source hx)] with y hy
  exact congrArg (fun u ↦ (f u).2) (a.val_symm hy)
end Adapted
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
abbrev Slices (P: AtlasF X (A × B)) (U: Set X) (F: X → A):=
  ∀ p: Level U F,Adapted P U F p
def Slices.atlas (a: Slices P U F): AtlasF (Level U F) B where
  e p:=(a p).slice
  mem p:=(a p).slice_mem
  shift i j _:=(a i).shift (a j)
lemma AtlasF.Smooth.congr {P: AtlasF X A} {x: X} {f g: X → B} (h: P.Smooth f x)
    (e: g =ᶠ[𝓝 x] f): P.Smooth g x:=
  ContDiffAt.congr_of_eventuallyEq h ((back_tendsto (P.mem x)).eventually e)
lemma AtlasF.Smooth.slice (a: Slices P U F) {f: X → C}
    (h: P.Smooth f p.val): a.atlas.Smooth (f ∘ Subtype.val) p:=by
  let e:=(a p).toOpenPartialHomeomorph
  have m:=(a p).mem
  have k:=((a p).mate _ m).1.1
  have v: ContDiffAt ℝ ∞ (f ∘ (P.e p.val).symm) ((P.e p.val ∘ e.symm) (e p)):=by
    rw [comp_apply,e.left_inv m]
    exact h
  have w: ContDiffAt ℝ ∞ (f ∘ e.symm) (e p):=by
    apply (v.comp _ k).congr_of_eventuallyEq
    filter_upwards [(back_tendsto (a:=e) (x:=p.val) m).eventually
      ((P.e p.val).eventually_left_inverse (P.mem p.val))] with y hy
    exact (congrArg f hy).symm
  rw [show e p = (0,(a p).slice p) from (a p).pair (a p).slice_mem] at w
  apply (w.comp _ (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
  filter_upwards [(a p).slice.open_target.mem_nhds
    ((a p).slice.map_source (a p).slice_mem)] with y hy
  exact congrArg f ((a p).val_symm hy)
def LocalUp (P: AtlasF X A) (Q: AtlasF Y A) (f: X → Y) (x: X): Prop:=
  ContinuousAt f x ∧ Up (Q.e (f x) ∘ f ∘ (P.e x).symm) (P.e x x)
lemma LocalUp.comp {Z: Type} [TopologicalSpace Z] {P: AtlasF X A} {Q: AtlasF Y A}
    {R: AtlasF Z A} {f: X → Y} {g: Y → Z} {x: X}
    (h: LocalUp P Q f x) (k: LocalUp Q R g (f x)): LocalUp P R (g ∘ f) x:=by
  have e: (Q.e (f x) ∘ f ∘ (P.e x).symm) (P.e x x) = Q.e (f x) (f x):=by
    simp [(P.e x).left_inv (P.mem x)]
  refine ⟨k.1.comp h.1,(h.2.trans k.2 e).congr ?_⟩
  filter_upwards [(h.1.tendsto.comp (back_tendsto (P.mem x))).eventually
    ((Q.e (f x)).eventually_left_inverse (Q.mem _))] with z hz
  exact (congrArg (R.e (g (f x)) ∘ g) hz).symm
lemma LocalUp.slice {Q: AtlasF Y B} {y: Y} (a: Slices P U F)
    {f: A × Y → X} {g: Y → Level U F}
    (h: LocalUp ((AtlasF.flat A).prod Q) P f (0,y))
    (he: (fun z ↦ F (f z)) =ᶠ[𝓝 (0,y)] Prod.fst)
    (hg: (fun v ↦ (g v).val) =ᶠ[𝓝 y] fun v ↦ f (0,v)):
    LocalUp Q a.atlas g y:=by
  let x:=g y
  let d:=(a x).toOpenPartialHomeomorph
  have hd: f (0,y) ∈ d.source:=hg.eq_of_nhds ▸ (a x).mem
  have tv: Tendsto (fun z: A × B ↦ (z.1,(Q.e y).symm z.2))
      (𝓝 (0,Q.e y y)) (𝓝 (0,y)):=
    continuousAt_fst.tendsto.prodMk_nhds ((back_tendsto (Q.mem y)).comp continuousAt_snd.tendsto)
  have k:=((a x).mate _ hd).2
  have hi: Up (fun z: A × B ↦ d (f (z.1,(Q.e y).symm z.2))) (0,Q.e y y):=by
    refine (h.2.trans k ?_).congr ?_
    · change P.e _ (f (0,(Q.e y).symm (Q.e y y))) = _
      rw [(Q.e y).left_inv (Q.mem y)]
    · filter_upwards [(h.1.tendsto.comp tv).eventually
        ((P.e (f (0,y))).eventually_left_inverse (P.mem _))] with u hu
      exact (congrArg d hu).symm
  have v: ∀ᶠ z: A × B in 𝓝 (0,Q.e y y),(d (f (z.1,(Q.e y).symm z.2))).1 = z.1:=by
    filter_upwards [tv.eventually he,
      (h.1.tendsto.comp tv).eventually (d.open_source.eventually_mem hd)] with z hz h'
    exact ((a x).eq _ h').trans hz
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ?_,
    ((slice_up hi.1 v).mp hi).congr ?_⟩
  · exact (h.1.comp (continuousAt_const.prodMk continuousAt_id)).congr hg.symm
  · filter_upwards [(back_tendsto (Q.mem y)).eventually hg] with z hz
    exact congrArg (fun u ↦ (d u).2) hz
lemma LocalUp.model {P: AtlasF X A} {Q: AtlasF Y A} {f: X → Y} {x: X}
    (h: LocalUp P Q f x) (L: A ≃L[ℝ] B):
    LocalUp (P.model L) (Q.model L) f x:=
  ⟨h.1,h.2.model L⟩
lemma LocalUp.prod {Z W: Type} [TopologicalSpace Z] [TopologicalSpace W]
    {P: AtlasF X A} {Q: AtlasF Y A} {R: AtlasF Z B} {S: AtlasF W B}
    {f: X → Y} {g: Z → W} {x: X} {z: Z}
    (h: LocalUp P Q f x) (h': LocalUp R S g z):
    LocalUp (P.prod R) (Q.prod S) (Prod.map f g) (x,z):=
  ⟨(h.1.comp continuousAt_fst).prodMk (h'.1.comp continuousAt_snd),h.2.prod h'.2⟩
lemma LocalUp.refl (P: AtlasF X A) (x: X): LocalUp P P id x:=
  ⟨continuousAt_id,Shift.refl (P.mem x)⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B: Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
lemma neg_det (h: 0 < Module.finrank ℝ A):
    ∃ R: A ≃L[ℝ] A,LinearMap.det R.toLinearEquiv.toLinearMap = -1:=by
  let C:=E (Module.finrank ℝ A - 1)
  let e: (ℝ × C) ≃L[ℝ] A:=ContinuousLinearEquiv.ofFinrankEq (by
    simp [Module.finrank_prod,C,E]
    omega)
  let r:=(ContinuousLinearEquiv.neg ℝ (M:=ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ C)
  refine ⟨e.symm.trans (r.trans e),?_⟩
  change LinearMap.det (e.toLinearEquiv.toLinearMap.comp
    (r.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap)) = _
  rw [LinearMap.det_conj]
  rw [show r.toLinearEquiv.toLinearMap = ((-1:ℝ) • (LinearMap.id: ℝ →ₗ[ℝ] ℝ)).prodMap
    (LinearMap.id: C →ₗ[ℝ] C) by ext <;> simp [r]]
  simp [LinearMap.det_prodMap,LinearMap.det_smul]
lemma extend_surj (L: A × B →L[ℝ] A) (h: Surjective L) (hb: 0 < Module.finrank ℝ B):
    ∃ v: A × B →L[ℝ] B,0 < (L.prod v).det:=by
  obtain ⟨u,hu⟩:=L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let f:=ContinuousLinearEquiv.equivOfRightInverse L u (fun y ↦ DFunLike.congr_fun hu y)
  let g: (LinearMap.ker L.toLinearMap) ≃L[ℝ] B:=
    ContinuousLinearEquiv.ofFinrankEq (by
      have t:=f.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod,Module.finrank_prod] at t
      exact (Nat.add_left_cancel t).symm)
  let e:=f.trans ((ContinuousLinearEquiv.refl ℝ A).prodCongr g)
  let v:=(ContinuousLinearMap.snd ℝ A B).comp (e: A × B →L[ℝ] A × B)
  have he: (L.prod v).toLinearMap = e.toLinearEquiv.toLinearMap:=rfl
  rcases lt_or_gt_of_ne e.toLinearEquiv.isUnit_det'.ne_zero with hn | hp
  · obtain ⟨R,hR⟩:=neg_det hb
    refine ⟨(R: B →L[ℝ] B).comp v,?_⟩
    change 0 < LinearMap.det (((LinearMap.id: A →ₗ[ℝ] A).prodMap
      R.toLinearEquiv.toLinearMap).comp e.toLinearEquiv.toLinearMap)
    rw [LinearMap.det_comp,LinearMap.det_prodMap,hR,LinearMap.det_id]
    simpa using hn
  · exact ⟨v,hp⟩
lemma Up.hasDeriv {f: A → A} {x: A} (h: Up f x):
    ∃ L: A ≃L[ℝ] A,HasFDerivAt f (L: A →L[ℝ] A) x:=by
  refine ⟨(fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero h.2.ne',?_⟩
  rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact h.diff.hasFDerivAt
lemma Up.oph {f: A → A} {x: A} (h: Up f x):
    ∃ d: OpenPartialHomeomorph A A,x ∈ d.source ∧ ⇑d = f:=by
  let:=FiniteDimensional.complete ℝ A
  obtain ⟨L,hL⟩:=h.hasDeriv
  exact ⟨h.1.toOpenPartialHomeomorph f hL (by simp),
    h.1.mem_toOpenPartialHomeomorph_source hL (by simp),rfl⟩
lemma Up.inverse {f: OpenPartialHomeomorph A A} {x: A}
    (hx: x ∈ f.source) (h: Up f x): Up f.symm (f x):=by
  let:=FiniteDimensional.complete ℝ A
  obtain ⟨L,hL⟩:=h.hasDeriv
  have ht:=f.map_source hx
  have hs: ContDiffAt ℝ ∞ f.symm (f x):=
    f.contDiffAt_symm (f₀':=L) ht (by rwa [f.left_inv hx]) (by rw [f.left_inv hx]; exact h.1)
  refine ⟨hs,?_⟩
  have e:=(show (f.symm ∘ f) =ᶠ[𝓝 x] _root_.id from f.eventually_left_inverse hx).fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (hs.differentiableAt (by simp)) h.diff,fderiv_id] at e
  have k: LinearMap.det ((fderiv ℝ f.symm (f x)).toLinearMap.comp
      (fderiv ℝ f x).toLinearMap) = 1:=by
    change LinearMap.det ((fderiv ℝ f.symm (f x)).comp (fderiv ℝ f x)).toLinearMap = 1
    rw [e]
    exact LinearMap.det_id
  rw [LinearMap.det_comp] at k
  exact pos_of_mul_pos_left (k.symm ▸ zero_lt_one) h.2.le
lemma Up.eventually_det {f: A → A} {x: A} (h: Up f x):
    ∀ᶠ y in 𝓝 x,0 < (fderiv ℝ f y).det:=
  (ContinuousLinearMap.continuous_det.continuousAt.comp
    (h.1.continuousAt_fderiv (by simp))).eventually (lt_mem_nhds h.2)
lemma AtlasF.Smooth.inChart {P: AtlasF X A} {f: X → B} {x i: X}
    (h: P.Smooth f x) (hx: x ∈ (P.e i).source):
    ContDiffAt ℝ ∞ (f ∘ (P.e i).symm) (P.e i x):=by
  have t:=(P.shift i x x hx (P.mem x)).1
  have k: ContDiffAt ℝ ∞ (f ∘ (P.e x).symm) ((P.e x ∘ (P.e i).symm) (P.e i x)):=by
    rw [comp_apply,(P.e i).left_inv hx]
    exact h
  apply (k.comp _ t).congr_of_eventuallyEq
  filter_upwards [(back_tendsto hx).eventually ((P.e x).eventually_left_inverse (P.mem x))]
    with z hz
  exact (congrArg f hz).symm
def Regular (P: AtlasF X B) (F: X → A) (x: X): Prop:=
  Surjective (fderiv ℝ (F ∘ (P.e x).symm) (P.e x x))
lemma adapted_exists {P: AtlasF X (A × B)} {F: X → A} {U: Set X} (hu: IsOpen U)
    (hs: ∀ x ∈ U,P.Smooth F x) (hb: 0 < Module.finrank ℝ B) (p: Level U F)
    (hr: Regular P F p): Nonempty (Adapted P U F p):=by
  let x:=p.val
  let d:=P.e x
  let f:=F ∘ d.symm
  have hm: x ∈ d.source:=P.mem x
  have hc: ContDiffAt ℝ ∞ f (d x):=hs x p.property.1
  obtain ⟨v,hv⟩:=extend_surj (fderiv ℝ f (d x)) hr hb
  let g: A × B → A × B:=fun y ↦ (f y,v y)
  have hg: Up g (d x):=by
    refine ⟨hc.prodMk v.contDiff.contDiffAt,?_⟩
    rw [((hc.differentiableAt (by simp)).hasFDerivAt.prodMk v.hasFDerivAt).fderiv]
    exact hv
  obtain ⟨b,hb',hb''⟩:=hg.oph
  obtain ⟨V,hV,ho,hx⟩:=mem_nhds_iff.mp ((d.continuousAt hm).eventually hg.eventually_det)
  let a:=(d.trans b).restrOpen (U ∩ V) (hu.inter ho)
  have mem: x ∈ a.source:=⟨⟨hm,hb'⟩,p.property.1,hx⟩
  refine ⟨⟨a,mem,fun _ h ↦ h.2.1,?_,?_⟩⟩
  · intro y hy
    change (b (d y)).1 = F y
    rw [hb'']
    exact congrArg F (d.left_inv hy.1.1)
  intro y hy
  have hy₁: y ∈ d.source:=hy.1.1
  have hy₂: d y ∈ b.source:=hy.1.2
  have h: Up b (d y):=by
    rw [hb'']
    exact ⟨((hs y hy.2.1).inChart hy₁).prodMk v.contDiff.contDiffAt,hV hy.2.2⟩
  have h₁: Shift d a y:=by
    apply h.congr
    filter_upwards [d.eventually_right_inverse (d.map_source hy₁)] with z hz
    exact congrArg b hz
  have h₂: Shift a d y:=by
    apply (h.inverse hy₂).congr
    filter_upwards [(back_tendsto hy₂).eventually
      (d.eventually_right_inverse (d.map_source hy₁))] with z hz
    exact hz
  exact ⟨h₂.trans hy hy₁ (P.mate_e x hy₁).1,(P.mate_e x hy₁).2.trans (P.mem y) hy₁ h₁⟩
def regularSlices {P: AtlasF X (A × B)} {F: X → A} {U: Set X} (hu: IsOpen U)
    (hs: ∀ x ∈ U,P.Smooth F x) (hb: 0 < Module.finrank ℝ B)
    (hr: ∀ x ∈ U,F x = 0 → Regular P F x): Slices P U F:=
  fun p ↦ Classical.choice (adapted_exists hu hs hb p (hr _ p.property.1 p.property.2))
lemma LocalUp.chart {P: AtlasF X A} {Q: AtlasF Y A} {f: X → Y} {x: X}
    (h: LocalUp P Q f x):
    ∃ a: OpenPartialHomeomorph X Y,x ∈ a.source ∧ ⇑a =ᶠ[𝓝 x] f:=by
  let d:=P.e x
  let e:=Q.e (f x)
  obtain ⟨b,hb,he⟩:=h.2.oph
  have hx:=P.mem x
  have hy:=Q.mem (f x)
  have h': b (d x) ∈ e.target:=by
    rw [he]
    simpa [d,e,(P.e x).left_inv hx] using (Q.e (f x)).map_source hy
  refine ⟨d.trans (b.trans e.symm),⟨hx,hb,h'⟩,?_⟩
  filter_upwards [d.eventually_left_inverse hx,h.1.eventually (e.eventually_left_inverse hy)]
    with y hy₁ hy₂
  change e.symm (b (d y)) = f y
  rw [he,comp_apply,comp_apply,show (P.e x).symm (d y) = y from hy₁]
  exact hy₂
lemma LocalUp.inverse {P: AtlasF X A} {Q: AtlasF Y A} {x: X}
    {a: OpenPartialHomeomorph X Y} (ha: x ∈ a.source) (h: LocalUp P Q a x):
    LocalUp Q P a.symm (a x):=by
  let d:=P.e x
  let e:=Q.e (a x)
  have hd:=P.mem x
  have he:=Q.mem (a x)
  let b:=d.symm.trans (a.trans e)
  have hx: d.symm (d x) = x:=d.left_inv hd
  have m: d x ∈ b.source:=
    ⟨d.map_source hd,by change d.symm (d x) ∈ (a.trans e).source; rw [hx]; exact ⟨ha,he⟩⟩
  have k: Up b (d x):=h.2
  have u:=k.inverse m
  rw [show b (d x) = e (a x) from congrArg (e ∘ a) hx] at u
  refine ⟨a.continuousAt_symm (a.map_source ha),?_⟩
  rw [a.left_inv ha]
  exact u
lemma LocalUp.congr {P: AtlasF X A} {Q: AtlasF Y A} {x: X} {f g: X → Y}
    (h: LocalUp P Q f x) (e: g =ᶠ[𝓝 x] f): LocalUp P Q g x:=by
  refine ⟨h.1.congr e.symm,?_⟩
  rw [e.eq_of_nhds]
  apply h.2.congr
  exact ((back_tendsto (P.mem x)).eventually e).mono fun _ he ↦ congrArg _ he
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open Metric Module
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B: Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {k: ℕ}
abbrev Round (k: ℕ):=EuclideanSpace ℝ (Fin (k+1))
def OntoSphere (P: AtlasF X A) (k: ℕ):=
  ∃ f: X → Round k,∀ x,P.Smooth f x ∧ ‖f x‖ = 1 ∧
    ∀ v,inner ℝ (f x) v = 0 → ∃ w,P.der f x w = v
variable {P: AtlasF X A}
lemma OntoSphere.lift {π: Y → X} {Q: AtlasF Y B}
    (h: OntoSphere P k) (g: ∀ y,∃ T: B → A,
      ContDiffAt ℝ ∞ T (Q.e y y) ∧ Surjective (fderiv ℝ T (Q.e y y)) ∧
      T (Q.e y y) = P.e (π y) (π y) ∧
      π ∘ (Q.e y).symm =ᶠ[𝓝 (Q.e y y)] (P.e (π y)).symm ∘ T):
    OntoSphere Q k:=by
  obtain ⟨f,hf⟩:=h
  refine ⟨f ∘ π,fun y ↦ ?_⟩
  obtain ⟨s,hs,hw⟩:=hf (π y)
  obtain ⟨T,ht,hd,he,hg⟩:=g y
  have h: ContDiffAt ℝ ∞ (f ∘ (P.e (π y)).symm) (T (Q.e y y)):=he.symm ▸
    (show ContDiffAt ℝ ∞ (f ∘ (P.e (π y)).symm) (P.e (π y) (π y)) from s)
  have hh: (f ∘ π) ∘ (Q.e y).symm =ᶠ[𝓝 (Q.e y y)] (f ∘ (P.e (π y)).symm) ∘ T:=
    hg.mono fun _ h' ↦ congrArg f h'
  refine ⟨(h.comp _ ht).congr_of_eventuallyEq hh,hs,fun v hv ↦ ?_⟩
  obtain ⟨w,hw⟩:=hw v hv
  obtain ⟨u,hu⟩:=hd w
  refine ⟨u,?_⟩
  unfold AtlasF.der
  rw [hh.fderiv_eq,fderiv_comp _ (h.differentiableAt (by simp))
    (ht.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,hu,he]
  exact hw
lemma OntoSphere.model (h: OntoSphere P k) (L: A ≃L[ℝ] B): OntoSphere (P.model L) k:=by
  apply h.lift (π:=id)
  exact fun y ↦ ⟨L.symm,L.symm.contDiff.contDiffAt,by
    rw [L.symm.hasFDerivAt.fderiv]; exact L.symm.surjective,L.symm_apply_apply _,.rfl⟩
lemma OntoSphere.swapH (h: OntoSphere P k) (e: Y ≃ₜ X): OntoSphere (P.swapH e) k:=by
  apply h.lift (π:=e)
  intro y
  refine ⟨id,contDiffAt_id,by rw [fderiv_id]; exact surjective_id,rfl,?_⟩
  exact Eventually.of_forall fun z ↦ e.apply_symm_apply _
lemma OntoSphere.prod (h: OntoSphere P k) (Q: AtlasF Y B): OntoSphere (P.prod Q) k:=by
  apply h.lift (π:=Prod.fst)
  exact fun y ↦ ⟨ContinuousLinearMap.fst ℝ A B,contDiffAt_fst,by
    rw [(ContinuousLinearMap.fst ℝ A B).hasFDerivAt.fderiv]
    exact fun a ↦ ⟨(a,0),rfl⟩,rfl,.rfl⟩
def radiusFn (x: Round k): ℝ:=‖x‖^2 - 1
lemma radius_eq (x: Round k): radiusFn x = 0 ↔ ‖x‖ = 1:=by
  unfold radiusFn
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h; rw [h]; norm_num
def roundIso (k: ℕ): Round k ≃L[ℝ] ℝ × E k:=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Round,E,finrank_prod,add_comm])
abbrev roundFlat (k: ℕ):=(AtlasF.flat (Round k)).model (roundIso k)
def roundSlices (hk: 0 < k):
    Slices (roundFlat k) univ radiusFn:=by
  apply regularSlices isOpen_univ
  · intro x _
    have hh: ContDiff ℝ ∞ (radiusFn: Round k → ℝ):=
      (contDiff_id.norm_sq ℝ).sub contDiff_const
    exact hh.contDiffAt.comp _ (roundIso k).symm.contDiff.contDiffAt
  · simpa [E] using hk
  intro x _ h
  let L:=roundIso k
  have hd:=(hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1:ℝ)
  have he: HasFDerivAt radiusFn (2 • innerSL ℝ x) (L.symm (L x)):=by
    rw [L.symm_apply_apply]; exact hd
  change Surjective (fderiv ℝ (radiusFn ∘ L.symm) (L x))
  rw [(he.comp _ L.symm.hasFDerivAt).fderiv]
  intro v
  refine ⟨L ((v/2) • x),?_⟩
  simp [inner_smul_right,real_inner_self_eq_norm_sq,(radius_eq x).mp h,two_smul]
  <;> ring
lemma round_injective (hk: 0 < k) (p: Level (univ: Set (Round k)) radiusFn):
    Injective ((roundSlices hk).atlas.der Subtype.val p):=by
  let a:=roundSlices hk p
  let e:=a.toOpenPartialHomeomorph
  let L:=roundIso k
  have h: Up (L ∘ e.symm) (e p.val):=(a.mate _ a.mem).1
  obtain ⟨T,ht⟩:=h.hasDeriv
  rw [show e p.val = (0,a.slice p) from a.pair a.mem] at ht
  let u:=ContinuousLinearMap.inr ℝ ℝ (E k)
  have he:=ht.comp (a.slice p) u.hasFDerivAt
  have hf: (Subtype.val ∘ a.slice.symm) =ᶠ[𝓝 (a.slice p)] L.symm ∘ (L ∘ e.symm) ∘ u:=by
    filter_upwards [a.slice.open_target.mem_nhds (a.slice.map_source a.mem)] with y hy
    simp only [comp_apply,L.symm_apply_apply]
    exact a.val_symm hy
  change Injective (fderiv ℝ (Subtype.val ∘ a.slice.symm) (a.slice p))
  erw [hf.fderiv_eq,(L.symm.hasFDerivAt.comp _ he).fderiv]
  exact L.symm.injective.comp (T.injective.comp (fun x y h ↦ congrArg Prod.snd h))
lemma orth_der {f: X → Round k} {x: X} (hs: P.Smooth f x) (hh: ∀ y,‖f y‖ = 1)
    (u: A): inner ℝ (f x) (P.der f x u) = 0:=by
  have eq: (fun z: Round k ↦ ‖z‖ ^ 2) ∘ (f ∘ (P.e x).symm) = const A (1:ℝ):=by
    ext z; simp [hh]
  have h:=((hasStrictFDerivAt_norm_sq _).hasFDerivAt.comp _ hs.has).fderiv
  rw [eq,fderiv_const,comp_apply,(P.e x).left_inv (P.mem x)] at h
  have t:=DFunLike.congr_fun h.symm u
  simpa [two_smul,← two_mul] using t
def sphereOp (x: Round k): Round k × ℝ →L[ℝ] Round k:=
  ContinuousLinearMap.fst ℝ _ _ + (ContinuousLinearMap.snd ℝ _ _).smulRight x
lemma sphereFrame (hk: 0 < k):
    ∃ P: AtlasF (sphere (0:Round k) 1) (E k),OntoSphere P k ∧
      Nonempty (Stable P Subtype.val ℝ (fun _ ↦ (univ: Set (Round k)))):=by
  let T:=Level (univ: Set (Round k)) radiusFn
  let Q:=(roundSlices hk).atlas
  let e: sphere (0:Round k) 1 ≃ₜ T:=
    Homeomorph.setCongr (show sphere (0:Round k) 1 =
      {x | x ∈ univ ∧ radiusFn x = 0} by ext x; simp [mem_sphere,radius_eq])
  have sm (x: T): Q.Smooth Subtype.val x:=
    AtlasF.Smooth.slice (f:=id) (roundSlices hk) (roundIso k).symm.contDiff.contDiffAt
  have norm (x: T): ‖x.val‖ = 1:=(radius_eq _).mp x.property.2
  have eq (x: T) (z: E k × ℝ):
      inner ℝ x.val (sphereOp x.val (Q.der Subtype.val x z.1,z.2)) = z.2:=by
    simp [sphereOp,inner_add_right,orth_der (sm x) norm,inner_smul_right,
      real_inner_self_eq_norm_sq,norm]
  let h: Stable Q Subtype.val ℝ (fun _ ↦ (univ: Set (Round k))):=by
    refine ⟨sm,fun x ↦ sphereOp x.val,continuous_clm_apply.mpr fun z ↦
      (continuous_const (y:=z.1)).add ((continuous_const (y:=z.2)).smul
        (continuous_subtype_val (p:=fun x: Round k ↦ x ∈ univ ∧ radiusFn x = 0))),fun x ↦ ?_⟩
    let L:=sphereOp x.val ∘L ((Q.der Subtype.val x).prodMap (ContinuousLinearMap.id ℝ ℝ))
    have hi: Injective L:=by
      intro u v he
      have eq₂:=(eq x u).symm.trans ((congrArg (inner ℝ x.val) he).trans (eq x v))
      refine Prod.ext (round_injective hk x ?_) eq₂
      change Q.der Subtype.val x u.1 + u.2 • x.val =
        Q.der Subtype.val x v.1 + v.2 • x.val at he
      rw [eq₂] at he
      exact add_right_cancel he
    exact bijOn_univ.mpr ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=L.toLinearMap) (by simp [Round,E,finrank_prod])).mp hi⟩
  have hq: OntoSphere Q k:=by
    refine ⟨Subtype.val,fun x ↦ ⟨sm x,norm x,fun v hv ↦ ?_⟩⟩
    have onto:=(h.onto x).surjOn
    change SurjOn (fun z: E k × ℝ ↦ sphereOp x.val (Q.der Subtype.val x z.1,z.2))
      univ univ at onto
    obtain ⟨u,_,hu⟩:=onto (mem_univ v)
    have he:=eq x u
    dsimp only at hu
    rw [hu,hv] at he
    exact ⟨u.1,by simpa [sphereOp,← he] using hu⟩
  exact ⟨_,hq.swapH e,⟨h.swapH e⟩⟩
lemma pointFrame {F: Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a: F):
    ∃ P: AtlasF (↥({a}: Set F)) (E 0),
      Nonempty (Stable P Subtype.val F (fun _ ↦ (univ: Set F))):=by
  let P:=(AtlasF.flat (E 0)).swapH
    (Homeomorph.homeomorphOfUnique (↥({a}: Set F)) (E 0))
  refine ⟨P,⟨⟨fun x ↦ ?_,fun _ ↦ ContinuousLinearMap.snd ℝ _ _,continuous_const,
    fun x ↦ bijOn_univ.mpr ⟨fun u v h ↦ Prod.ext (Subsingleton.elim _ _) h,
      fun v ↦ ⟨(0,v),rfl⟩⟩⟩⟩⟩
  exact (contDiffAt_const (c:=a)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ ((P.e x).symm z).property)
lemma pairFrame {m: ℕ} (hk: 0 < k) (hm: 0 < m):
    ∃ P: AtlasF (↥(sphere (0:Round k) 1 ×ˢ sphere (0:Round m) 1)) (E k × E m),
      OntoSphere P k ∧ Nonempty (Stable P Subtype.val (ℝ × ℝ)
        (fun _ ↦ (univ: Set (Round k × Round m)))):=by
  obtain ⟨P,h,⟨p⟩⟩:=sphereFrame hk
  obtain ⟨Q,_,⟨q⟩⟩:=sphereFrame hm
  let e:=Homeomorph.Set.prod (sphere (0:Round k) 1) (sphere (0:Round m) 1)
  refine ⟨_,(h.prod Q).swapH e,?_⟩
  have t:=(p.prod q).swapH e
  have he: ((fun _ ↦ (univ: Set (Round k)) ×ˢ (univ: Set (Round m))) ∘ e) =
      (fun _ ↦ (univ: Set (Round k × Round m))):=by simp [comp_def]
  rw [he] at t
  exact ⟨t⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {O U W: Set X} {p q r: ℕ}
def piece (O: Set X) (n: ℕ): Submodule ℝ (Cochain X n):=
  Cy O univ n ⊓ (Ex O univ n).exists_isCompl.choose
lemma piece_split (O: Set X) (n: ℕ):
    ∃ f: Cochain X n →ₗ[ℝ] piece O n,∀ a,δ a ∈ V O → a - (f a).val ∈ Ex O univ n:=by
  have h:=(Ex O univ n).exists_isCompl.choose_spec.symm
  let F:=Submodule.projection _ _ h
  have hf (a: Cochain X n): a - F a ∈ Ex O univ n:=
    Submodule.sub_projection_mem h a
  let g: Cy O univ n →ₗ[ℝ] piece O n:=
    (F.comp (Cy O univ n).subtype).codRestrict _ fun a ↦
      ⟨by
        have eq:=sub_mem a.property (Ex_le_Cy _ _ _ (hf a.val))
        rwa [sub_sub_cancel] at eq,
      (Submodule.projectionOnto _ _ h a.val).property⟩
  obtain ⟨f,hg⟩:=g.exists_extend
  refine ⟨f,fun a ha ↦ ?_⟩
  have e: (f a).val = F a:=
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨a,Cy_open.mpr ha⟩)
  rw [e]
  exact hf a
def pick (O: Set X) (n: ℕ):=(piece_split O n).choose
lemma pick_sub {a: Cochain X p} (ha: δ a ∈ V O):
    a - (pick O p a).val ∈ Ex O univ p:=(piece_split O p).choose_spec _ ha
lemma pick_unique {a: piece O p} (ha: a.val ∈ Ex O univ p): a = 0:=
  Subtype.ext (Submodule.disjoint_def.mp
    (Ex O univ p).exists_isCompl.choose_spec.disjoint _ ha a.property.2)
lemma pick_id (a: piece O p): pick O p a.val = a:=
  (sub_eq_zero.mp (pick_unique (a:=a - pick O p a.val) (pick_sub a.property.1.2))).symm
def H (O: Set X):=DirectSum ℕ fun n ↦ ↥(piece O n)
instance (O: Set X): AddCommGroup (H O):=by unfold H; infer_instance
instance (O: Set X): Module ℝ (H O):=by unfold H; infer_instance
def cls (O: Set X) {n: ℕ}: Cochain X n →ₗ[ℝ] H O:=
  (DirectSum.lof ℝ ℕ (fun i ↦ ↥(piece O i)) n).comp (pick O n)
def op {B: Type} [AddCommGroup B] [Module ℝ B]
    (O: Set X) (f: ∀ n,Cochain X n →ₗ[ℝ] B): H O →ₗ[ℝ] B:=
  DirectSum.toModule ℝ ℕ B fun i ↦ (f i).comp (piece O i).subtype
lemma op_cls {B: Type} [AddCommGroup B] [Module ℝ B]
    (f: ∀ n,Cochain X n →ₗ[ℝ] B) {a: Cochain X p} (ha: δ a ∈ V O)
    (hf: ∀ b ∈ Ex O univ p,f p b = 0): op O f (cls O a) = f p a:=by
  have e:=hf _ (pick_sub ha)
  rw [map_sub,sub_eq_zero] at e
  erw [op,cls,LinearMap.comp_apply,DirectSum.toModule_lof]
  exact e.symm
lemma cls_zero {a: Cochain X p} (ha: a ∈ Ex O univ p): cls O a = 0:=by
  have e:=pick_unique (a:=pick O p a) (by
    have h:=sub_mem ha (pick_sub (Ex_cy ha))
    rwa [sub_sub_cancel] at h)
  erw [cls,LinearMap.comp_apply,e,map_zero]; rfl
lemma cls_zero_iff {a: Cochain X p} (ha: δ a ∈ V O):
    cls O a = 0 ↔ a ∈ Ex O univ p:=by
  refine ⟨fun he ↦ ?_,cls_zero⟩
  have h: pick O p a = 0:=by
    unfold cls at he
    change (DirectSum.lof ℝ ℕ (fun i ↦ ↥(piece O i)) p) (pick O p a) = 0 at he
    simpa using congrArg (fun z: DirectSum ℕ (fun i ↦ ↥(piece O i)) ↦ z p) he
  simpa [h] using pick_sub ha
lemma cls_eq {a b: Cochain X p} (hab: a - b ∈ Ex O univ p): cls O a = cls O b:=
  sub_eq_zero.mp (by simpa only [map_sub] using cls_zero hab)
lemma cls_ind {P: H O → Prop} (x: H O) (h0: P 0)
    (hp: ∀ {n} (a: Cochain X n),δ a ∈ V O → P (cls O a))
    (ha: ∀ x y,P x → P y → P (x+y)): P x:=by
  refine DirectSum.induction_on x h0 (fun i a ↦ ?_) ha
  have e:=hp a.val a.property.1.2
  erw [cls,LinearMap.comp_apply,pick_id] at e
  exact e
lemma op_at {B: Type} [AddCommGroup B] [Module ℝ B]
    (f: ∀ n,Cochain X n →ₗ[ℝ] B) (a: Cochain X p):
    op O f (cls O a) = f p (pick O p a).val:=by
  erw [op,cls,LinearMap.comp_apply,DirectSum.toModule_lof]; rfl
def cupH (O: Set X): H O →ₗ[ℝ] H O →ₗ[ℝ] H O:=
  op (B:=H O →ₗ[ℝ] H O) O fun p ↦ LinearMap.mk
    { toFun:=fun a ↦ op (B:=H O) O fun q ↦ (cls O).comp (cu (p+q) a)
      map_add':=by
        intro a b
        ext x: 1
        induction x using cls_ind with
        | h0 => simp
        | hp => simp [op_at]
        | ha x y hx hy => rw [map_add _ x y,map_add _ x y,hx,hy] }
    (by
      intro r a
      ext x: 1
      induction x using cls_ind with
      | h0 => simp
      | hp => simp [op_at]
      | ha x y hx hy => simp only [map_add,hx,hy])
lemma cu_cy (hr: r = p+q) {a: Cochain X p} {b: Cochain X q}
    (ha: δ a ∈ V O) (hb: δ b ∈ V O): δ (cu r a b) ∈ V O:=by
  rw [δ_cu hr]
  exact add_mem (V_cul ha _) (Submodule.smul_mem _ _ (V_cur _ hb))
lemma cupH_cls {a: Cochain X p} {b: Cochain X q}
    (ha: δ a ∈ V O) (hb: δ b ∈ V O):
    cupH O (cls O a) (cls O b) = cls O (cu (p+q) a b):=by
  unfold cupH
  rw [op_cls _ ha]
  · exact op_cls (fun q ↦ (cls O).comp (cu (p+q) a)) hb fun z hz ↦
      cls_zero (cu_Ex_r rfl hz ha fun _ hx ↦ .inr ⟨hx,id⟩)
  intro z hz
  apply LinearMap.ext
  intro x
  induction x using cls_ind with
  | h0 => simp
  | @hp q b hb =>
    change op O (fun q ↦ (cls O).comp (cu (p+q) z)) (cls O b) = 0
    rw [op_cls _ hb]
    · exact cls_zero (cu_Ex_l rfl hz hb fun _ hx ↦ .inr ⟨hx,id⟩)
    · exact fun v hv ↦ cls_zero (cu_Ex_r rfl hv (Ex_cy hz) fun _ hx ↦ .inr ⟨hx,id⟩)
  | ha x y hx hy => rw [map_add,hx,hy]; simp
instance (O: Set X): Mul (H O):=⟨fun a b ↦ cupH O a b⟩
instance (O: Set X): One (H O):=⟨cls O one⟩
lemma cls_mul (hr: r = p+q) {a: Cochain X p} {b: Cochain X q}
    (ha: δ a ∈ V O) (hb: δ b ∈ V O):
    cls O a * cls O b = cls O (cu r a b):=by subst r; exact cupH_cls ha hb
lemma one_cy: δ (one: Cochain X 0) ∈ V O:=by rw [δ_one]; exact zero_mem _
instance (O: Set X): Ring (H O) where
  left_distrib a b c:=map_add (cupH O a) b c
  right_distrib a b c:=by change cupH O (a+b) c = _; rw [map_add]; rfl
  zero_mul x:=by change cupH O 0 x = _; rw [map_zero]; rfl
  mul_zero x:=map_zero (cupH O x)
  one_mul x:=by
    change cupH O (cls O one) x = x
    induction x using cls_ind with
    | h0 => rw [map_zero]
    | hp a ha => change cls O one * cls O a = _; rw [cls_mul (zero_add _).symm one_cy ha,cu_one]
    | ha x y hx hy => rw [map_add,hx,hy]
  mul_one x:=by
    change cupH O x (cls O one) = x
    induction x using cls_ind with
    | h0 => rw [map_zero]; rfl
    | hp a ha => rw [cupH_cls ha one_cy]; exact congrArg (cls O) (one_cu a)
    | ha x y hx hy => rw [map_add,LinearMap.add_apply,hx,hy]
  mul_assoc x y z:=by
    change cupH O (cupH O x y) z = cupH O x (cupH O y z)
    induction x using cls_ind with
    | h0 => simp
    | ha x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
    | @hp p a ha =>
      induction y using cls_ind with
      | h0 => simp
      | ha x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
      | @hp q b hb =>
        induction z using cls_ind with
        | h0 => simp
        | ha x y hx hy => simp only [map_add,hx,hy]
        | @hp r c hc =>
          rw [cupH_cls ha hb,cupH_cls hb hc,cupH_cls (cu_cy rfl ha hb) hc,
            show cupH O (cls O a) (cls O (cu (q+r) b c)) =
              cls O (cu (p+q+r) a (cu (q+r) b c)) from
                cls_mul (by omega) ha (cu_cy rfl hb hc),
            cu_assoc _ _ _ rfl rfl rfl]
instance (O: Set X): Algebra ℝ (H O):=
  Algebra.ofModule (fun r x y ↦ by change cupH O (r • x) y = _; rw [map_smul]; rfl)
    fun _ x _ ↦ map_smul (cupH O x) _ _
def pureH (n: ℕ) (x: H O):=∃ a: Cochain X n,δ a ∈ V O ∧ cls O a = x
lemma pureH.mul {x y: H O} (hx: pureH p x) (hy: pureH q y) (hr: r = p+q):
    pureH r (x*y):=by
  obtain ⟨a,ha,rfl⟩:=hx
  obtain ⟨b,hb,rfl⟩:=hy
  exact ⟨_,cu_cy hr ha hb,(cls_mul hr ha hb).symm⟩
lemma pureH.add {x y: H O} (hx: pureH p x) (hy: pureH p y): pureH p (x+y):=by
  obtain ⟨a,ha,rfl⟩:=hx
  obtain ⟨b,hb,rfl⟩:=hy
  exact ⟨a+b,by rw [map_add]; exact add_mem ha hb,map_add _ _ _⟩
lemma pureH.smul {x: H O} (hx: pureH p x) (r: ℝ): pureH p (r • x):=by
  obtain ⟨a,ha,rfl⟩:=hx
  exact ⟨r • a,by rw [map_smul]; exact Submodule.smul_mem _ r ha,map_smul _ _ _⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open MO362233Top
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {O U W: Set X} {N: Set Y} {T: Set Z} {p q r: ℕ} {f g: X → Y}
lemma positive_comm {x: H O} (hx: pureH q x) (hq: Even q) (hq0: 0 < q)
    (y: H O): Commute x y:=by
  induction y using cls_ind with
  | h0 => exact Commute.zero_right _
  | ha _ _ h k => exact h.add_right k
  | @hp p u hu =>
    obtain ⟨v,hv,rfl⟩:=hx
    change cls O v * cls O u = cls O u * cls O v
    obtain ⟨m,hm⟩: ∃ m,p+q = m+1:=⟨p+q-1,by omega⟩
    rw [cls_mul (r:=m+1) (by omega) hv hu,cls_mul hm.symm hu hv]
    apply cls_eq
    refine Ex_open.2 ⟨cup1 m u v,fun x hx ↦ ?_⟩
    obtain ⟨A,hA,hxA,h1⟩:=hu x hx
    obtain ⟨B,hB,hxB,h2⟩:=hv x hx
    refine ⟨A ∩ B,hA.inter hB,⟨hxA,hxB⟩,fun s hs hst ↦ sub_eq_zero.2 ?_⟩
    exact (delta_cup1 hm.symm hq hq0
      (fun f ↦ h1 _ (continuous_ps hs f) fun t ↦ (hst _).1)
      (fun f ↦ h2 _ (continuous_ps hs f) fun t ↦ (hst _).2)).symm
lemma pure_one (O: Set X): pureH 0 (1: H O):=⟨one,one_cy,rfl⟩
lemma pure_zero (O: Set X) (p: ℕ): pureH p (0: H O):=
  ⟨0,by rw [map_zero]; exact zero_mem _,map_zero _⟩
lemma pureH.pow {x: H O} (hx: pureH p x) (n: ℕ): pureH (p*n) (x^n):=by
  induction n with
  | zero => simpa using pure_one O
  | succ n ih => rw [pow_succ]; exact ih.mul hx (Nat.mul_succ _ _)
def projH (p: ℕ): H O →ₗ[ℝ] H O:=
  (DirectSum.lof ℝ ℕ (fun i ↦ ↥(piece O i)) p).comp (DirectSum.component ℝ ℕ _ p)
lemma projH_cls (a: Cochain X q):
    projH p (cls O a) = if q = p then cls O a else 0:=by
  by_cases he: q = p
  · subst q; rw [if_pos rfl]; erw [projH,cls,LinearMap.comp_apply,LinearMap.comp_apply,DirectSum.component.lof_self]
  rw [if_neg he]
  erw [projH,cls,LinearMap.comp_apply,LinearMap.comp_apply,DirectSum.component.of]
  rw [dif_neg he,map_zero]; rfl
lemma projH_pure (p: ℕ) (x: H O): pureH p (projH p x):=by
  induction x using cls_ind with
  | h0 => rw [map_zero]; exact pure_zero _ _
  | @hp n a ha =>
    rw [projH_cls]
    split
    · subst n; exact ⟨a,ha,rfl⟩
    · exact pure_zero _ _
  | ha x y hx hy => rw [map_add]; exact hx.add hy
lemma pureH.proj {x: H O} (hx: pureH q x) (p: ℕ):
    projH p x = if q = p then x else 0:=by
  obtain ⟨_,_,rfl⟩:=hx
  exact projH_cls _
structure Arrow (O: Set X) (N: Set Y) (f: X → Y): Prop where
  src: IsOpen O
  cont: ContinuousOn f O
  maps: MapsTo f O N
lemma Arrow.comp {g: Y → Z} (hg: Arrow N T g) (hf: Arrow O N f):
    Arrow O T (g ∘ f):=
  ⟨hf.src,hg.cont.comp hf.cont hf.maps,hg.maps.comp hf.maps⟩
lemma Arrow.cyc (h: Arrow O N f) {a: Cochain Y p} (ha: δ a ∈ V N):
    δ (pull f a) ∈ V O:=
  V_sub (V_pull ha h.src h.cont) fun _ hx ↦ ⟨hx,h.maps hx⟩
lemma Arrow.ex (h: Arrow O N f) {a: Cochain Y p} (ha: a ∈ Ex N univ p):
    pull f a ∈ Ex O univ p:=Ex_pull h.src h.cont h.maps (subset_univ _) ha
def act0 (O: Set X) (N: Set Y) (f: X → Y): H N →ₗ[ℝ] H O:=
  op N fun _ ↦ (cls O).comp (pull f)
lemma act0_cls (h: Arrow O N f) {a: Cochain Y p} (ha: δ a ∈ V N):
    act0 O N f (cls N a) = cls O (pull f a):=
  op_cls (fun _ ↦ (cls O).comp (pull f)) ha fun _ hb ↦ cls_zero (h.ex hb)
def act (h: Arrow O N f): H N →ₐ[ℝ] H O:=
  AlgHom.ofLinearMap (act0 O N f) (act0_cls h one_cy) (by
    change ∀ x y,act0 O N f (x*y) = act0 O N f x * act0 O N f y
    intro x y
    induction x using cls_ind with
    | h0 => simp
    | ha x z hx hz => simp only [add_mul,map_add,hx,hz]
    | hp a ha =>
      induction y using cls_ind with
      | h0 => simp
      | ha y z hy hz => simp only [mul_add,map_add,hy,hz]
      | hp b hb =>
        rw [cls_mul rfl ha hb,act0_cls h (cu_cy rfl ha hb),pull_cu,
          act0_cls h ha,act0_cls h hb,cls_mul rfl (h.cyc ha) (h.cyc hb)])
lemma act_cls (h: Arrow O N f) {a: Cochain Y p} (ha: δ a ∈ V N):
    act h (cls N a) = cls O (pull f a):=act0_cls h ha
lemma pureH.act {x: H N} (hx: pureH p x) (h: Arrow O N f):
    pureH p (act h x):=by
  obtain ⟨a,ha,rfl⟩:=hx
  exact ⟨_,h.cyc ha,(act_cls h ha).symm⟩
lemma act_proj (h: Arrow O N f) (x: H N) (p: ℕ):
    act h (projH p x) = projH p (act h x):=by
  induction x using cls_ind with
  | h0 => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hp a ha => rw [projH_cls,act_cls h ha,projH_cls]; split <;> simp [act_cls h ha]
lemma act_comp {g: Y → Z} (hg: Arrow N T g) (hf: Arrow O N f) (x: H T):
    act hf (act hg x) = act (hg.comp hf) x:=by
  induction x using cls_ind with
  | h0 => simp
  | hp a ha => rw [act_cls hg ha,act_cls hf (hg.cyc ha),act_cls _ ha]; rfl
  | ha _ _ hx hy => simp only [map_add,hx,hy]
lemma act_congr (hf: Arrow O N f) (hg: Arrow O N g) (e: EqOn f g O) (x: H N):
    act hf x = act hg x:=by
  induction x using cls_ind with
  | h0 => simp
  | ha _ _ hx hy => simp only [map_add,hx,hy]
  | hp a ha =>
    rw [act_cls hf ha,act_cls hg ha]
    apply cls_eq
    refine V_le_Ex _ _ _ fun x hx ↦ ⟨O,hf.src,hx,fun s _ hs ↦ sub_eq_zero.mpr ?_⟩
    exact congrArg a (funext fun t ↦ e (hs t))
def incH (ho: IsOpen U) (h: U ⊆ O): Arrow U O id:=⟨ho,continuousOn_id,h⟩
def res (ho: IsOpen U) (h: U ⊆ O): H O →ₐ[ℝ] H U:=act (incH ho h)
lemma res_cls (ho: IsOpen U) (h: U ⊆ O) {a: Cochain X p} (ha: δ a ∈ V O):
    res ho h (cls O a) = cls U a:=act_cls (incH ho h) ha
lemma res_refl (ho: IsOpen O) (x: H O): res ho Subset.rfl x = x:=by
  induction x using cls_ind with
  | h0 => simp
  | hp a ha => exact res_cls ho _ ha
  | ha _ _ hx hy => simp only [map_add,hx,hy]
lemma res_comp (ho: IsOpen U) (hu: IsOpen W) (h: U ⊆ O) (k: W ⊆ U) (x: H O):
    res hu k (res ho h x) = res hu (k.trans h) x:=act_comp _ _ _
lemma act_hom (hf: Arrow O N f) (hg: Arrow O N g)
    (F: X × ℝ → Y) (hF: ContinuousOn F (O ×ˢ univ)) (hN: ∀ x ∈ O,∀ t,F (x,t) ∈ N)
    (h0: ∀ x ∈ O,F (x,0) = f x) (h1: ∀ x ∈ O,F (x,1) = g x) (x: H N):
    act hf x = act hg x:=by
  have h (t: ℝ): Arrow O N (fun x ↦ F (x,t)):=
    ⟨hf.src,hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx,trivial⟩,
      fun _ hx ↦ hN _ hx t⟩
  rw [← act_congr (h 0) hf h0,← act_congr (h 1) hg h1]
  symm
  induction x using cls_ind with
  | h0 => simp
  | hp a ha => rw [act_cls _ ha,act_cls _ ha]; exact cls_eq (hom_loc hf.src hF hN ha)
  | ha _ _ hx hy => simp only [map_add,hx,hy]
lemma act_id {f: X → X} (hf: Arrow O O f) (he: EqOn f id O) (x: H O): act hf x = x:=
  (act_congr hf (incH hf.src Subset.rfl) he x).trans (res_refl hf.src x)
lemma act_equiv (hf: Arrow O N f) {r: Y → X} (hr: Arrow N O r)
    (h: EqOn (r ∘ f) id O) (k: EqOn (f ∘ r) id N): Bijective (act hf):=
  ⟨LeftInverse.injective (g:=act hr) (fun x ↦ by rw [act_comp,act_id _ k]),
    RightInverse.surjective (g:=act hr) (fun x ↦ by rw [act_comp,act_id _ h])⟩
lemma exact_diff {p: ℕ} (O: Set X) (b: Cochain X p): δ b ∈ Ex O univ (p+1):=
  by exact Ex_open.mpr ⟨b,by rw [sub_self]; exact zero_mem _⟩
lemma pureH.represent {x: H O} (hx: pureH p x) (hu: IsOpen U) (h: U ⊆ O)
    (hz: res hu h x = 0):
    ∃ a: Cochain X p,δ a ∈ V O ∧ cls O a = x ∧ a ∈ V U:=by
  obtain ⟨a,ha,rfl⟩:=hx
  rw [res_cls hu h ha,cls_zero_iff (V_mono h ha)] at hz
  cases p with
  | zero => exact ⟨a,ha,rfl,hz⟩
  | succ n =>
    obtain ⟨b,hb⟩:=Ex_open.mp hz
    have e:=exact_diff O b
    exact ⟨_,by rw [map_sub]; exact sub_mem ha (Ex_cy e),
      by rw [map_sub,cls_zero e,sub_zero],hb⟩
lemma cover_mul {x y: H O} (hx: pureH p x) (hy: pureH q y)
    (hu: IsOpen U) (hw: IsOpen W) (h: U ⊆ O) (k: W ⊆ O)
    (hc: O ⊆ U ∪ W) (ex: res hu h x = 0) (ey: res hw k y = 0): x*y = 0:=by
  obtain ⟨a,ha,rfl,ea⟩:=hx.represent hu h ex
  obtain ⟨b,hb,rfl,eb⟩:=hy.represent hw k ey
  rw [cls_mul rfl ha hb]
  exact cls_zero (V_le_Ex _ _ _ (V_mono hc (V_union (V_cul ea _) (V_cur _ eb))))
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O U W T: Set X} {p q: ℕ}
structure MV (O U W T: Set X): Prop where
  u: IsOpen U
  w: IsOpen W
  union: U ∪ W = O
  inter: U ∩ W = T
namespace MV
variable (m: MV O U W T)
include m
lemma o: IsOpen O:=m.union ▸ m.u.union m.w
lemma t: IsOpen T:=m.inter ▸ m.u.inter m.w
lemma uo: U ⊆ O:=m.union ▸ subset_union_left
lemma wo: W ⊆ O:=m.union ▸ subset_union_right
lemma tu: T ⊆ U:=m.inter ▸ inter_subset_left
lemma tw: T ⊆ W:=m.inter ▸ inter_subset_right
lemma toO: T ⊆ O:=m.tu.trans m.uo
lemma van {a: Cochain X p} (h: a ∈ V U) (k: a ∈ V W): a ∈ V O:=
  m.union ▸ V_union h k
variable [CompletelyNormalSpace X]
lemma sep: ∃ L: Set X,U ∩ closure L ⊆ T ∧ W ∩ closure Lᶜ ⊆ T:=by
  have h1: closure (W \ U) ⊆ Uᶜ:=closure_minimal (diff_subset_compl _ _) m.u.isClosed_compl
  have h2: closure (U \ W) ⊆ Wᶜ:=closure_minimal (diff_subset_compl _ _) m.w.isClosed_compl
  obtain ⟨L,hL,K,hK,h⟩:=Filter.disjoint_iff.mp (completely_normal
    (show Disjoint (closure (W \ U)) (U \ W) from disjoint_left.mpr fun _ a b ↦ h1 a b.1)
    (disjoint_left.mpr fun _ a b ↦ h2 b a.1))
  refine ⟨L,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · rw [← m.inter]
    refine ⟨hx.1,by_contra fun hn ↦ ?_⟩
    have e: L ⊆ (interior K)ᶜ:=fun _ a b ↦ disjoint_left.mp h a (interior_subset b)
    exact closure_minimal e isOpen_interior.isClosed_compl hx.2
      (subset_interior_iff_mem_nhdsSet.mpr hK ⟨hx.1,hn⟩)
  · rw [← m.inter]
    refine ⟨by_contra fun hn ↦ ?_,hx.1⟩
    rw [closure_compl] at hx
    exact hx.2 (subset_interior_iff_mem_nhdsSet.mpr hL ⟨hx.1,hn⟩)
def L:=m.sep.choose
lemma left {a: Cochain X p} (h: a ∈ V T): cut m.L a ∈ V U:=
  V_cut' (V_mono m.sep.choose_spec.1 h)
lemma right {a: Cochain X p} (h: a ∈ V T): cut m.Lᶜ a ∈ V W:=
  V_cut' (V_mono m.sep.choose_spec.2 h)
lemma glue {a b: Cochain X p} (h: a - b ∈ V T):
    ∃ c,c - a ∈ V U ∧ c - b ∈ V W:=by
  refine ⟨a - cut m.L (a-b),by rw [sub_right_comm,sub_self,zero_sub]; exact neg_mem (m.left h),?_⟩
  rw [sub_right_comm,← eq_sub_of_add_eq' (cut_compl m.L (a-b))]
  exact m.right h
def j (p: ℕ): Cochain X p →ₗ[ℝ] Cochain X (p+1):=cu (p+1) (δ (chi m.L))
lemma j₁ {a: Cochain X p} (ha: δ a ∈ V T): m.j p a - δ (cut m.L a) ∈ V U:=by
  rw [δ_cut,j,sub_add_cancel_left]
  exact neg_mem (m.left ha)
lemma j₂ {a: Cochain X p} (ha: δ a ∈ V T):
    m.j p a - δ (cut m.L a - a) ∈ V W:=by
  rw [map_sub,δ_cut,j,sub_sub_eq_add_sub,add_sub_add_left_eq_sub]
  rw [← eq_sub_of_add_eq' (cut_compl m.L (δ a))]
  exact m.right ha
lemma jcy {a: Cochain X p} (ha: δ a ∈ V T): δ (m.j p a) ∈ V O:=by
  have e:=V_δ (m.j₁ ha)
  have f:=V_δ (m.j₂ ha)
  rw [map_sub,δδ,sub_zero] at e f
  exact m.van e f
lemma jrel {a b: Cochain X p} {z: Cochain X (p+1)}
    (ha: z - δ a ∈ V U) (hb: z - δ b ∈ V W):
    cls O (m.j p (a-b)) = cls O z:=by
  have hc: δ (a-b) ∈ V T:=by
    have e:=sub_mem (V_mono m.tw hb) (V_mono m.tu ha)
    rw [map_sub]; rwa [sub_sub_sub_cancel_left] at e
  apply cls_eq
  refine Ex_open.mpr ⟨cut m.L (a-b) - a,m.van ?_ ?_⟩
  · rw [map_sub δ,sub_sub_sub_comm]
    exact sub_mem (m.j₁ hc) ha
  · have e:=sub_mem (m.j₂ hc) hb
    rw [map_sub δ,map_sub δ] at e
    rw [map_sub δ]
    convert e using 1
    abel
lemma jex {a: Cochain X p} (ha: a ∈ Ex T univ p): cls O (m.j p a) = 0:=by
  have v {b: Cochain X p} (hb: b ∈ V T): cls O (m.j p b) = 0:=by
    apply cls_zero
    refine V_le_Ex _ _ _ (m.van ?_ ?_)
    · exact sub_add_cancel (m.j p b) (δ (cut m.L b)) ▸
        add_mem (m.j₁ (V_δ hb)) (V_δ (m.left hb))
    · have e:=m.j₂ (V_δ hb)
      rw [show cut m.L b - b = -cut m.Lᶜ b by
        rw [← neg_sub,← eq_sub_of_add_eq' (cut_compl m.L b)]] at e
      simpa using add_mem e (V_δ (neg_mem (m.right hb)))
  cases p with
  | zero => exact v ha
  | succ p =>
    obtain ⟨b,hb⟩:=Ex_open.mp ha
    have e:=m.jrel (a:=δ b) (b:=0) (z:=0)
      (by rw [δδ,sub_zero]; exact zero_mem _) (by simp)
    rw [sub_zero,map_zero] at e
    have f:=v hb
    rwa [map_sub,map_sub,e,sub_zero] at f
def D: H T →ₗ[ℝ] H O:=op T fun p ↦ (cls O).comp (m.j p)
lemma D_cls {a: Cochain X p} (ha: δ a ∈ V T):
    m.D (cls T a) = cls O (m.j p a):=
  op_cls (fun p ↦ (cls O).comp (m.j p)) ha fun _ hb ↦ m.jex hb
lemma D_pure {x: H T} (hx: pureH p x): pureH (p+1) (m.D x):=by
  obtain ⟨a,ha,rfl⟩:=hx
  exact ⟨_,m.jcy ha,(m.D_cls ha).symm⟩
lemma D_mul (x: H T) (y: H O):
    m.D (x * res m.t m.toO y) = m.D x * y:=by
  induction x using cls_ind with
  | h0 => simp
  | ha a b h k => simp only [add_mul,map_add,h,k]
  | @hp p a ha =>
    induction y using cls_ind with
    | h0 => simp
    | ha b c h k => simp only [mul_add,map_add,h,k]
    | @hp q b hb =>
      have he:=V_mono m.toO hb
      rw [res_cls _ _ hb,cls_mul rfl ha he,m.D_cls (cu_cy rfl ha he),m.D_cls ha,
        cls_mul (r:=p+q+1) (by omega) (m.jcy ha) hb]
      unfold j
      rw [cu_assoc _ _ _ (by omega) rfl (by omega)]
lemma D_lift {a b: Cochain X p} {z: Cochain X (p+1)}
    (ha: z - δ a ∈ V U) (hb: z - δ b ∈ V W):
    δ (a-b) ∈ V T ∧ m.D (cls T (a-b)) = cls O z:=by
  have e:=sub_mem (V_mono m.tw hb) (V_mono m.tu ha)
  rw [sub_sub_sub_cancel_left,← map_sub] at e
  exact ⟨e,(m.D_cls e).trans (m.jrel ha hb)⟩
lemma D_zero (x: H U) (y: H W):
    m.D (res m.t m.tu x - res m.t m.tw y) = 0:=by
  rw [map_sub]
  suffices h: m.D (res m.t m.tu x) = 0 by
    rw [h,zero_sub,neg_eq_zero]
    induction y using cls_ind with
    | h0 => simp
    | ha _ _ a b => simp [map_add,a,b]
    | hp b hb =>
      rw [res_cls _ _ hb]
      simpa using (m.D_lift (a:=0) (b:=b) (z:=0) (by simp)
        (by rw [zero_sub]; exact neg_mem hb)).2
  induction x using cls_ind with
  | h0 => simp
  | ha _ _ a b => simp [map_add,a,b]
  | hp a ha =>
    rw [res_cls _ _ ha]
    simpa using (m.D_lift (a:=a) (b:=0) (z:=0)
      (by rw [zero_sub]; exact neg_mem ha) (by simp)).2
lemma zero_D (x: H T):
    res m.u m.uo (m.D x) = 0 ∧ res m.w m.wo (m.D x) = 0:=by
  induction x using cls_ind with
  | h0 => simp
  | ha _ _ h k => simp [map_add,h.1,h.2,k.1,k.2]
  | hp a ha =>
    rw [m.D_cls ha,res_cls _ _ (m.jcy ha),res_cls _ _ (m.jcy ha)]
    exact ⟨cls_zero (Ex_open.mpr ⟨_,m.j₁ ha⟩),cls_zero (Ex_open.mpr ⟨_,m.j₂ ha⟩)⟩
lemma from_D {x: H O} (hx: pureH (p+1) x)
    (hu: res m.u m.uo x = 0) (hw: res m.w m.wo x = 0):
    ∃ a,pureH p a ∧ m.D a = x:=by
  obtain ⟨z,hz,rfl⟩:=hx
  rw [res_cls _ _ hz,cls_zero_iff (V_mono m.uo hz)] at hu
  rw [res_cls _ _ hz,cls_zero_iff (V_mono m.wo hz)] at hw
  obtain ⟨a,ha⟩:=Ex_open.mp hu
  obtain ⟨b,hb⟩:=Ex_open.mp hw
  exact ⟨_,⟨_,(m.D_lift ha hb).1,rfl⟩,(m.D_lift ha hb).2⟩
lemma zero_0 {x: H O} (hx: pureH 0 x)
    (hu: res m.u m.uo x = 0) (hw: res m.w m.wo x = 0): x = 0:=by
  obtain ⟨z,hz,rfl⟩:=hx
  rw [res_cls _ _ hz,cls_zero_iff (V_mono m.uo hz)] at hu
  rw [res_cls _ _ hz,cls_zero_iff (V_mono m.wo hz)] at hw
  exact cls_zero (m.van hu hw)
lemma to_D {x: H T} (hx: pureH p x) (h: m.D x = 0):
    ∃ a b,pureH p a ∧ pureH p b ∧ res m.t m.tu a - res m.t m.tw b = x:=by
  obtain ⟨z,hz,rfl⟩:=hx
  rw [m.D_cls hz,cls_zero_iff (m.jcy hz)] at h
  obtain ⟨c,hc⟩:=Ex_open.mp h
  have e:=sub_mem (V_mono m.uo hc) (m.j₁ hz)
  have f:=sub_mem (V_mono m.wo hc) (m.j₂ hz)
  rw [sub_sub_sub_cancel_left,← map_sub] at e f
  refine ⟨_,_,⟨_,e,rfl⟩,⟨_,f,rfl⟩,?_⟩
  rw [res_cls _ _ e,res_cls _ _ f,← map_sub,sub_sub_sub_cancel_right,sub_sub_cancel]
lemma match_res {x: H U} {y: H W} (hx: pureH p x) (hy: pureH p y)
    (h: res m.t m.tu x = res m.t m.tw y):
    ∃ z,pureH p z ∧ res m.u m.uo z = x ∧ res m.w m.wo z = y:=by
  obtain ⟨a,ha,rfl⟩:=hx
  obtain ⟨b,hb,rfl⟩:=hy
  rw [res_cls _ _ ha,res_cls _ _ hb,← sub_eq_zero,← map_sub,cls_zero_iff
    (by rw [map_sub]; exact sub_mem (V_mono m.tu ha) (V_mono m.tw hb))] at h
  suffices g: ∃ d,d - a ∈ Ex U univ p ∧ d - b ∈ Ex W univ p by
    obtain ⟨d,hd,he⟩:=g
    have hf:=m.van (by simpa using add_mem (Ex_cy hd) ha)
      (by simpa using add_mem (Ex_cy he) hb)
    exact ⟨_,⟨_,hf,rfl⟩,(res_cls _ _ hf).trans (cls_eq hd),(res_cls _ _ hf).trans (cls_eq he)⟩
  cases p with
  | zero => exact m.glue h
  | succ p =>
    obtain ⟨c,hc⟩:=Ex_open.mp h
    rw [sub_right_comm] at hc
    obtain ⟨d,hd,he⟩:=m.glue hc
    exact ⟨d,Ex_open.mpr ⟨-c,by rw [map_neg,sub_neg_eq_add]; convert hd using 1; abel⟩,
      V_le_Ex _ _ _ he⟩
lemma natural [CompletelyNormalSpace Y] {A B C E: Set Y} (n: MV A B C E) {f: X → Y}
    (hf: Arrow O A f) (hu: Arrow U B f) (hw: Arrow W C f) (ht: Arrow T E f)
    (x: H E): m.D (act ht x) = act hf (n.D x):=by
  induction x using cls_ind with
  | h0 => simp
  | ha _ _ h k => simp only [map_add,h,k]
  | hp a ha =>
    rw [act_cls ht ha,n.D_cls ha,act_cls hf (n.jcy ha)]
    have e:=V_sub (V_pull (n.j₁ ha) m.u hu.cont) fun _ hx ↦ ⟨hx,hu.maps hx⟩
    have g:=V_sub (V_pull (n.j₂ ha) m.w hw.cont) fun _ hx ↦ ⟨hx,hw.maps hx⟩
    rw [map_sub,← δ_pull] at e g
    have h:=(m.D_lift e g).2
    rwa [map_sub (pull f),sub_sub_cancel] at h
end MV
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O U W T: Set X} {A B C J: Set Y} {p q r d: ℕ} {f: Y → X}
variable {ι: Type} [Fintype ι] {w: ι → ℕ}
def Grade (w p: ℕ) (x: H O):=(∃ q,q+w=p ∧ pureH q x) ∨ x = 0
lemma Grade.of_le {x: H O} (h: Grade r p x) (hr: r ≤ p): pureH (p-r) x:=by
  rcases h with ⟨q,e,hq⟩|rfl
  · rwa [show p-r=q by omega]
  · exact pure_zero _ _
lemma Grade.sub {x y: H O} (h: Grade r p x) (k: Grade r p y): Grade r p (x-y):=by
  by_cases he: r ≤ p
  · refine .inl ⟨p-r,by omega,?_⟩
    simpa [sub_eq_add_neg] using (h.of_le he).add ((k.of_le he).smul (-1))
  right
  rcases h with ⟨_,_,_⟩|rfl
  · omega
  rcases k with ⟨_,_,_⟩|rfl
  · omega
  exact sub_zero _
lemma Grade.res {x: H O} (h: Grade r p x) (hu: IsOpen U) (k: U ⊆ O):
    Grade r p (res hu k x):=by
  rcases h with ⟨q,e,hq⟩|rfl
  · exact .inl ⟨q,e,hq.act (incH hu k)⟩
  · exact .inr (map_zero _)
lemma pure_sum {g: ι → H O} (hg: ∀ i,pureH p (g i)): pureH p (∑ i,g i):=
  Finset.sum_induction _ _ (fun _ _ ↦ pureH.add) (pure_zero _ _) (fun i _ ↦ hg i)
def exH (hf: Arrow A O f) (b: ι → H A) (x: ι → H O):=∑ i,act hf (x i) * b i
def HB (d: ℕ) (w: ι → ℕ) (hf: Arrow A O f) (b: ι → H A): Prop:=
  ∀ ⦃p: ℕ⦄,p ≤ d → ∀ ⦃y: H A⦄,pureH p y →
    ∃! x: ι → H O,(∀ i,Grade (w i) p (x i)) ∧ exH hf b x = y
variable {hf: Arrow A O f} {b: ι → H A}
lemma exH_pure (hf: Arrow A O f) (hb: ∀ i,pureH (w i) (b i))
    {x: ι → H O} (hx: ∀ i,Grade (w i) p (x i)): pureH p (exH hf b x):=by
  apply pure_sum
  intro i
  rcases hx i with ⟨q,e,hq⟩|h
  · exact (hq.act hf).mul (hb i) e.symm
  · rw [h,map_zero,zero_mul]; exact pure_zero _ _
lemma exH_sub (hf: Arrow A O f) (b: ι → H A) (x y: ι → H O):
    exH hf b (fun i ↦ x i - y i) = exH hf b x - exH hf b y:=by
  simp only [exH,map_sub,sub_mul,Finset.sum_sub_distrib]
lemma exH_res (hf: Arrow A O f) (hu: Arrow B U f) (h: IsOpen U)
    (k: U ⊆ O) (l: B ⊆ A) (b: ι → H A) (x: ι → H O):
    exH hu (fun i ↦ res hu.src l (b i)) (fun i ↦ res h k (x i)) =
      res hu.src l (exH hf b x):=by
  simp only [exH,map_sum,map_mul,res,act_comp]
lemma HB.inj (hh: HB d w hf b) (hb: ∀ i,pureH (w i) (b i))
    (hp: p ≤ d) {x y: ι → H O} (hx: ∀ i,Grade (w i) p (x i))
    (hy: ∀ i,Grade (w i) p (y i)) (he: exH hf b x = exH hf b y): x = y:=
  (hh hp (exH_pure hf hb hy)).unique ⟨hx,he⟩ ⟨hy,rfl⟩
lemma HB.zero (hh: HB d w hf b) (hp: p ≤ d) {x: ι → H O}
    (hx: ∀ i,Grade (w i) p (x i)) (he: exH hf b x = 0): ∀ i,x i = 0:=by
  have h: x = fun _ ↦ 0:=
    (hh hp (pure_zero _ _)).unique ⟨hx,he⟩ ⟨fun _ ↦ .inr rfl,by simp [exH]⟩
  exact fun i ↦ congrFun h i
namespace MV
variable [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
variable (m: MV O U W T) (n: MV A B C J)
include m
lemma d_grade {x: H T} (h: Grade r p x): Grade r (p+1) (m.D x):=by
  rcases h with ⟨q,e,hq⟩|rfl
  · exact .inl ⟨q+1,by omega,m.D_pure hq⟩
  · exact .inr (map_zero _)
lemma grade_from {x: H O} (h: Grade r (p+1) x) (hu: res m.u m.uo x = 0)
    (hw: res m.w m.wo x = 0): ∃ a,Grade r p a ∧ m.D a = x:=by
  rcases h with ⟨q,e,hq⟩|rfl
  · cases q with
    | zero => exact ⟨0,.inr rfl,(map_zero _).trans (m.zero_0 hq hu hw).symm⟩
    | succ q =>
      obtain ⟨a,ha,he⟩:=m.from_D hq hu hw
      exact ⟨a,.inl ⟨_,by omega,ha⟩,he⟩
  · exact ⟨0,.inr rfl,map_zero _⟩
lemma grade_zero {x: H O} (h: Grade r 0 x) (hu: res m.u m.uo x = 0)
    (hw: res m.w m.wo x = 0): x = 0:=by
  rcases h with ⟨q,e,hq⟩|h
  · exact m.zero_0 (by rwa [show 0=q by omega]) hu hw
  · exact h
lemma grade_match {x: H U} {y: H W} (hx: Grade r p x) (hy: Grade r p y)
    (he: res m.t m.tu x = res m.t m.tw y):
    ∃ z,Grade r p z ∧ res m.u m.uo z = x ∧ res m.w m.wo z = y:=by
  by_cases hl: r ≤ p
  · obtain ⟨z,hz,h⟩:=m.match_res (hx.of_le hl) (hy.of_le hl) he
    exact ⟨z,.inl ⟨_,by omega,hz⟩,h⟩
  rcases hx with ⟨_,_,_⟩|rfl
  · omega
  rcases hy with ⟨_,_,_⟩|rfl
  · omega
  exact ⟨0,.inr rfl,map_zero _,map_zero _⟩
lemma d_expand (hf: Arrow A O f) (hu: Arrow B U f) (hw: Arrow C W f)
    (ht: Arrow J T f) (b: ι → H A) (x: ι → H T):
    n.D (exH ht (fun i ↦ res n.t n.toO (b i)) x) =
    exH hf b (fun i ↦ m.D (x i)):=by
  simp only [exH,map_sum,n.D_mul,n.natural m hf hu hw ht]
lemma hb_union (hf: Arrow A O f) (hu: Arrow B U f) (hw: Arrow C W f)
    (ht: Arrow J T f) (hb: ∀ i,pureH (w i) (b i))
    (hh: HB d w hu (fun i ↦ res n.u n.uo (b i)))
    (hk: HB d w hw (fun i ↦ res n.w n.wo (b i)))
    (hg: HB d w ht (fun i ↦ res n.t n.toO (b i))):
    HB d w hf b:=by
  intro p hp y hy
  let bu:=fun i ↦ res n.u n.uo (b i)
  let bw:=fun i ↦ res n.w n.wo (b i)
  let bt:=fun i ↦ res n.t n.toO (b i)
  have eu (x: ι → H U):
      exH ht bt (fun i ↦ res m.t m.tu (x i)) = res n.t n.tu (exH hu bu x):=by
    rw [← exH_res hu ht m.t m.tu n.tu]
    simp only [bu,bt,res_comp]
  have ew (x: ι → H W):
      exH ht bt (fun i ↦ res m.t m.tw (x i)) = res n.t n.tw (exH hw bw x):=by
    rw [← exH_res hw ht m.t m.tw n.tw]
    simp only [bw,bt,res_comp]
  have uniq (z: ι → H O) (hz: ∀ i,Grade (w i) p (z i)) (he: exH hf b z = 0):
      ∀ i,z i = 0:=by
    have hu0:=hh.zero hp (fun i ↦ (hz i).res m.u m.uo)
      (by rw [exH_res hf hu m.u m.uo n.uo,he,map_zero])
    have hw0:=hk.zero hp (fun i ↦ (hz i).res m.w m.wo)
      (by rw [exH_res hf hw m.w m.wo n.wo,he,map_zero])
    cases p with
    | zero => exact fun i ↦ m.grade_zero (hz i) (hu0 i) (hw0 i)
    | succ p =>
      choose a ha ea using fun i ↦ m.grade_from (hz i) (hu0 i) (hw0 i)
      have ep: p ≤ d:=by omega
      obtain ⟨x,y',hx,hy',eq⟩:=n.to_D
        (exH_pure ht (b:=bt) (fun i ↦ (hb i).act (incH n.t n.toO)) ha)
        (by rw [m.d_expand n hf hu hw ht b a,show (fun i ↦ m.D (a i)) = z from funext ea,he])
      obtain ⟨u,⟨gu,eu'⟩⟩:=(hh ep hx).exists
      obtain ⟨v,⟨gv,ev'⟩⟩:=(hk ep hy').exists
      have eax:=hg.inj (fun i ↦ (hb i).act (incH n.t n.toO)) ep
        (fun i ↦ ((gu i).res m.t m.tu).sub ((gv i).res m.t m.tw)) ha
        (by rw [exH_sub,eu,ew,eu',ev',eq])
      intro i
      rw [← ea,← eax]
      exact m.D_zero _ _
  obtain ⟨u,⟨gu,eu'⟩⟩:=(hh hp (hy.act (incH n.u n.uo))).exists
  obtain ⟨v,⟨gv,ev'⟩⟩:=(hk hp (hy.act (incH n.w n.wo))).exists
  change exH hu bu u = res n.u n.uo y at eu'
  change exH hw bw v = res n.w n.wo y at ev'
  have e:=hg.inj (fun i ↦ (hb i).act (incH n.t n.toO)) hp
    (fun i ↦ (gu i).res m.t m.tu) (fun i ↦ (gv i).res m.t m.tw)
    (by rw [eu,ew,eu',ev',res_comp,res_comp])
  choose z hz zu zw using fun i ↦ m.grade_match (gu i) (gv i) (congrFun e i)
  suffices he: ∃ x,(∀ i,Grade (w i) p (x i)) ∧ exH hf b x = y by
    obtain ⟨x,hx,ex⟩:=he
    refine ⟨x,⟨hx,ex⟩,fun x' h ↦ funext fun i ↦ sub_eq_zero.mp ?_⟩
    exact uniq _ (fun i ↦ (h.1 i).sub (hx i)) (by rw [exH_sub,h.2,ex,sub_self]) i
  have h: pureH p (exH hf b z - y):=by
    simpa [sub_eq_add_neg] using (exH_pure hf hb hz).add (hy.smul (-1))
  have a: res n.u n.uo (exH hf b z - y) = 0:=by
    rw [map_sub,← exH_res hf hu m.u m.uo n.uo,funext zu,eu',sub_self]
  have c: res n.w n.wo (exH hf b z - y) = 0:=by
    rw [map_sub,← exH_res hf hw m.w m.wo n.wo,funext zw,ev',sub_self]
  cases p with
  | zero => exact ⟨z,hz,sub_eq_zero.mp (n.zero_0 h a c)⟩
  | succ p =>
    obtain ⟨s,hs,es⟩:=n.from_D h a c
    obtain ⟨u',⟨gu',eu''⟩⟩:=(hg (by omega: p ≤ d) hs).exists
    refine ⟨_,fun i ↦ (hz i).sub (m.d_grade (gu' i)),?_⟩
    rw [exH_sub,← m.d_expand n hf hu hw ht,eu'',es,sub_sub_cancel]
end MV
lemma H_empty (x: H (∅: Set X)): x = 0:=by
  induction x using cls_ind with
  | h0 => rfl
  | ha _ _ h k => rw [h,k,zero_add]
  | hp _ _ => exact cls_zero (V_le_Ex _ _ _ (fun _ e ↦ e.elim))
lemma Arrow.all (h: Continuous f): Arrow univ univ f:=
  ⟨isOpen_univ,h.continuousOn,mapsTo_univ _ _⟩
lemma Arrow.pre (h: Continuous f) (hu: IsOpen U): Arrow (f ⁻¹' U) U f:=
  ⟨hu.preimage h,h.continuousOn,fun _ hx ↦ hx⟩
def Over (d: ℕ) (w: ι → ℕ) (h: Continuous f) (b: ι → H (univ: Set Y)) (O: Set X):=
  ∀ (U: Set X) (hu: IsOpen U),U ⊆ O →
    HB d w (Arrow.pre h hu) (fun i ↦ res (hu.preimage h) (subset_univ _) (b i))
variable [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
variable {h: Continuous f} {e: ι → H (univ: Set Y)}
lemma Over.union (hb: ∀ i,pureH (w i) (e i))
    (hu: IsOpen U) (hw: IsOpen W) (a: Over d w h e U) (c: Over d w h e W):
    Over d w h e (U ∪ W):=by
  intro O ho k
  have m: MV O (O ∩ U) (O ∩ W) (O ∩ U ∩ (O ∩ W)):=
    ⟨ho.inter hu,ho.inter hw,by rw [← inter_union_distrib_left,inter_eq_self_of_subset_left k],rfl⟩
  have n: MV (f ⁻¹' O) (f ⁻¹' (O ∩ U)) (f ⁻¹' (O ∩ W)) (f ⁻¹' (O ∩ U ∩ (O ∩ W))):=
    ⟨m.u.preimage h,m.w.preimage h,by rw [← preimage_union,m.union],rfl⟩
  apply m.hb_union n (Arrow.pre h ho) (Arrow.pre h m.u) (Arrow.pre h m.w)
    (Arrow.pre h m.t) (w:=w) (b:=fun i ↦ res (ho.preimage h) (subset_univ _) (e i))
    (fun i ↦ (hb i).act (incH (ho.preimage h) (subset_univ _)))
  · simpa only [res_comp] using a _ m.u inter_subset_right
  · simpa only [res_comp] using c _ m.w inter_subset_right
  · simpa only [res_comp] using a _ m.t (m.tu.trans inter_subset_right)
lemma hb_cover {α: Type} (hb: ∀ i,pureH (w i) (e i)) (V: α → Set X)
    (ho: ∀ i,IsOpen (V i)) (ha: ∀ i,Over d w h e (V i))
    (s: Finset α) (hs: univ ⊆ ⋃ i ∈ s,V i): HB d w (Arrow.all h) e:=by
  classical
  have a: Over d w h e (⋃ i ∈ s,V i):=by
    clear hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
      intro U hu k
      obtain rfl:=Set.eq_empty_of_subset_empty k
      intro p hp y hy
      refine ⟨fun _ ↦ 0,⟨fun i ↦ .inr rfl,?_⟩,fun x _ ↦ funext fun i ↦ H_empty (x i)⟩
      simp only [exH,map_zero,zero_mul,Finset.sum_const_zero]
      exact (H_empty y).symm
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (ha i).union hb (ho i) (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j) ih
  have g:=a univ isOpen_univ hs
  change HB d w (Arrow.all h) (fun i ↦ res isOpen_univ Subset.rfl (e i)) at g
  simpa only [res_refl] using g
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A U W T: Set Y} {O: Set X} {B: Set Z} {p q r: ℕ}
variable {f: Y → X} {hf: Arrow A O f}
lemma Arrow.onSet (hf: Arrow A O f) (hu: IsOpen U) (i: U ⊆ A):
    Arrow U O f:=⟨hu,hf.cont.mono i,hf.maps.mono_left i⟩
lemma res_act (hf: Arrow A O f) (hu: IsOpen U) (i: U ⊆ A) (x: H O):
    res hu i (act hf x) = act (hf.onSet hu i) x:=act_comp _ _ _
lemma pureH.sub {x y: H O} (hx: pureH p x) (hy: pureH p y): pureH p (x-y):=by
  simpa [sub_eq_add_neg] using hx.add (hy.smul (-1))
lemma pureH.pre (hf: Arrow A O f) (h: Surjective (MO362233Gauss.act hf)) {x: H A}
    (hx: pureH p x): ∃ y,pureH p y ∧ MO362233Gauss.act hf y = x:=by
  obtain ⟨z,rfl⟩:=h x
  exact ⟨_,projH_pure p z,by rw [act_proj,hx.proj,if_pos rfl]⟩
lemma Grade.mul_act {x: H O} {z: H A} (hx: Grade r p x)
    (hz: pureH r z) (hf: Arrow A O f): pureH p (z * act hf x):=by
  rcases hx with ⟨q,e,h⟩|rfl
  · exact hz.mul (h.act hf) (by omega)
  · rw [map_zero,mul_zero]; exact pure_zero _ _
structure PairH (r: ℕ) (hf: Arrow A O f) (z: H A): Prop where
  pure: pureH r z
  span: ∀ ⦃p⦄ ⦃y: H A⦄,pureH p y →
    ∃ x b,pureH p x ∧ Grade r p b ∧ act hf x + z * act hf b = y
  ind: ∀ ⦃p⦄ ⦃x b: H O⦄,pureH p x → Grade r p b →
    act hf x + z * act hf b = 0 → x = 0 ∧ b = 0
variable {z: H A}
lemma PairH.inj (h: PairH r hf z) {x: H O} (hx: pureH p x) (he: act hf x = 0):
    x = 0:=(h.ind hx (b:=0) (.inr rfl) (by simp [he])).1
lemma PairH.lift {g: Z → Y} (hg: Arrow B A g) (he: Bijective (act hg))
    (h: PairH r hf z): PairH r (hf.comp hg) (act hg z) where
  pure:=h.pure.act hg
  span p y hy:=by
    obtain ⟨a,ha,rfl⟩:=hy.pre hg he.2
    obtain ⟨x,b,hx,hb,rfl⟩:=h.span ha
    exact ⟨x,b,hx,hb,by rw [map_add,map_mul,act_comp,act_comp]⟩
  ind p x b hx hb e:=h.ind hx hb (he.1 (by rw [map_add,map_mul,act_comp,act_comp,e,map_zero]))
lemma PairH.change {g: Y → X} (hg: Arrow A O g) (he: EqOn f g A)
    (h: PairH r hf z): PairH r hg z:=by
  have e: act hf = act hg:=AlgHom.ext fun _ ↦ act_congr hf hg he _
  exact ⟨h.pure,fun p y hy ↦ by rw [← e]; exact h.span hy,
    fun p x b hx hb h0 ↦ h.ind hx hb (by rw [e]; exact h0)⟩
variable [CompletelyNormalSpace Y]
structure Attach (r: ℕ) (hf: Arrow A O f) (m: MV A U W T) (z: H T): Prop where
  inter: PairH r (hf.onSet m.t m.toO) z
  right: Bijective (act (hf.onSet m.w m.wo))
  left: ∀ ⦃p⦄ ⦃y: H U⦄,pureH p y →
    ∃ x,pureH p x ∧ act (hf.onSet m.t m.toO) x = res m.t m.tu y
namespace Attach
variable {m: MV A U W T} {u: H T} (h: Attach r hf m u)
include h
lemma unique {x: H O} (hx: Grade (r+1) p x) (e: m.D u * act hf x = 0): x = 0:=by
  rcases hx with ⟨q,e',hx⟩ | hx
  · rw [← m.D_mul,res_act] at e
    have hu:=h.inter.pure.mul (hx.act (hf.onSet m.t m.toO)) rfl
    obtain ⟨a,b,ha,hb,g⟩:=m.to_D hu e
    obtain ⟨a',ha',ea⟩:=h.left ha
    obtain ⟨b',hb',rfl⟩:=hb.pre _ h.right.2
    rw [res_act,← ea,← map_sub] at g
    exact (h.inter.ind (hb'.sub ha') (.inl ⟨q,by omega,hx⟩)
      (by rw [← g,← map_add]; simp)).2
  · exact hx
lemma kernel {y: H A} (hy: pureH p y) (hu: res m.u m.uo y = 0):
    ∃ b,Grade (r+1) p b ∧ m.D u * act hf b = y:=by
  obtain ⟨a,ha,ea⟩:=(hy.act (incH m.w m.wo)).pre _ h.right.2
  change _ = res m.w m.wo y at ea
  have hw: res m.w m.wo y = 0:=by
    have e:=congrArg (res m.t m.tw) ea
    rw [res_act,res_comp,← res_comp m.u m.t m.uo m.tu,hu,map_zero] at e
    rw [← ea,h.inter.inj ha e,map_zero]
  cases p with
  | zero => exact ⟨0,.inr rfl,by rw [map_zero,mul_zero,m.zero_0 hy hu hw]⟩
  | succ p =>
    obtain ⟨v,hv,rfl⟩:=m.from_D hy hu hw
    obtain ⟨x,b,hx,hb,rfl⟩:=h.inter.span hv
    have e: m.D (act (hf.onSet m.t m.toO) x) = 0:=by
      simpa only [res_act,map_zero,sub_zero] using m.D_zero (act (hf.onSet m.u m.uo) x) 0
    refine ⟨b,?_,by rw [map_add,e,zero_add,← m.D_mul,res_act]⟩
    rcases hb with ⟨q,e,hq⟩|h0
    · exact .inl ⟨q,by omega,hq⟩
    · exact .inr h0
lemma pair (hl: Bijective (act (hf.onSet m.u m.uo))): PairH (r+1) hf (m.D u) where
  pure:=m.D_pure h.inter.pure
  span p y hy:=by
    obtain ⟨x,hx,ex⟩:=(hy.act (incH m.u m.uo)).pre _ hl.2
    obtain ⟨b,hb,eb⟩:=h.kernel (hy.sub (hx.act hf)) (by rw [map_sub,res_act,ex]; exact sub_self _)
    exact ⟨x,b,hx,hb,by rw [eb,add_sub_cancel]⟩
  ind p x b hx hb e:=by
    have eq:=congrArg (res m.u m.uo) e
    rw [map_add,res_act,map_mul,(m.zero_D u).1,zero_mul,add_zero,map_zero] at eq
    obtain rfl:=hl.1 (eq.trans (map_zero _).symm)
    rw [map_zero,zero_add] at e
    exact ⟨rfl,h.unique hb e⟩
end Attach
lemma PairH.suspend (m: MV A U W T)
    (hu: Bijective (act (hf.onSet m.u m.uo))) (hw: Bijective (act (hf.onSet m.w m.wo)))
    {u: H T} (h: PairH r (hf.onSet m.t m.toO) u): PairH (r+1) hf (m.D u):=by
  refine Attach.pair ⟨h,hw,?_⟩ hu
  intro p y hy
  obtain ⟨x,hx,rfl⟩:=hy.pre _ hu.2
  exact ⟨x,hx,(res_act _ _ _ _).symm⟩
lemma PairH.disjoint (m: MV A U W (∅: Set Y))
    (hu: Bijective (act (hf.onSet m.u m.uo))) (hw: Bijective (act (hf.onSet m.w m.wo))):
    ∃ v,PairH 0 hf v ∧ res m.u m.uo v = 0 ∧ res m.w m.wo v = 1:=by
  obtain ⟨v,hv,ev,ev'⟩:=m.match_res (pure_zero U 0) (pure_one W)
    (by rw [H_empty (res _ _ _),H_empty (res _ _ (1: H W))])
  refine ⟨v,⟨hv,?_,?_⟩,ev,ev'⟩
  · intro p y hy
    obtain ⟨x,hx,ex⟩:=(hy.act (incH m.u m.uo)).pre _ hu.2
    obtain ⟨t,ht,et⟩:=(hy.act (incH m.w m.wo)).pre _ hw.2
    have hg: Grade 0 p (t-x):=.inl ⟨p,rfl,ht.sub hx⟩
    refine ⟨x,t-x,hx,hg,sub_eq_zero.mp ?_⟩
    have h1: res m.u m.uo (act hf x + v * act hf (t-x) - y) = 0:=by
      rw [map_sub,map_add,map_mul,ev,zero_mul,add_zero,res_act,ex]; exact sub_self _
    have h2: res m.w m.wo (act hf x + v * act hf (t-x) - y) = 0:=by
      rw [map_sub,map_add,map_mul,ev',one_mul,← map_add,← map_add,add_sub_cancel,res_act,et]
      exact sub_self _
    have h:=((hx.act hf).add (hg.mul_act hv hf)).sub hy
    cases p with
    | zero => exact m.zero_0 h h1 h2
    | succ p =>
      obtain ⟨a,_,e⟩:=m.from_D h h1 h2
      rw [H_empty a,map_zero] at e
      exact e.symm
  · intro p x b hx hb e
    have eq:=congrArg (res m.u m.uo) e
    rw [map_add,map_mul,ev,zero_mul,add_zero,res_act,map_zero] at eq
    obtain rfl:=hu.1 (eq.trans (map_zero _).symm)
    apply And.intro rfl
    have eg:=congrArg (res m.w m.wo) e
    rw [map_add,map_mul,ev',one_mul,res_act,res_act,map_zero,map_zero,zero_add] at eg
    exact hw.1 (eg.trans (map_zero _).symm)
def IsoH (d: ℕ) (hf: Arrow A O f):=
  ∀ ⦃p⦄,p ≤ d → ∀ ⦃y⦄,pureH p y → ∃! x,pureH p x ∧ act hf x = y
lemma IsoH.comp {d: ℕ} {g: Z → Y} {hg: Arrow B A g}
    (h: IsoH d hf) (k: IsoH d hg): IsoH d (hf.comp hg):=by
  intro p hp y hy
  obtain ⟨u,⟨hu,eu⟩,ku⟩:=k hp hy
  obtain ⟨x,⟨hx,ex⟩,kx⟩:=h hp hu
  exact ⟨x,⟨hx,by rw [← act_comp hf hg,ex,eu]⟩,fun t ht ↦
    kx _ ⟨ht.1,ku _ ⟨ht.1.act hf,by rw [act_comp,ht.2]⟩⟩⟩
lemma IsoH.hb {d: ℕ} (h: IsoH d hf): HB d (fun _: Unit ↦ 0) hf (fun _ ↦ 1):=by
  intro p hp y hy
  obtain ⟨x,⟨hx,ex⟩,kx⟩:=h hp hy
  refine ⟨fun _ ↦ x,⟨fun _ ↦ .inl ⟨p,rfl,hx⟩,by simp [exH,ex]⟩,?_⟩
  rintro t ⟨ht,et⟩
  funext i
  cases i
  exact kx _ ⟨(ht ()).of_le (Nat.zero_le _),by simpa [exH] using et⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {O: Set X} {A U W T: Set Y} {B: Set Z} {r: ℕ}
lemma firstH (ho: IsOpen O) (ha: IsOpen A): Arrow (O ×ˢ A) O Prod.fst:=
  ⟨ho.prod ha,continuous_fst.continuousOn,fun _ hx ↦ hx.1⟩
lemma secondH (ho: IsOpen O) (ha: IsOpen A): Arrow (O ×ˢ A) A Prod.snd:=
  ⟨ho.prod ha,continuous_snd.continuousOn,fun _ hx ↦ hx.2⟩
lemma MV.prod (m: MV A U W T) (ho: IsOpen O):
    MV (O ×ˢ A) (O ×ˢ U) (O ×ˢ W) (O ×ˢ T):=
  ⟨ho.prod m.u,ho.prod m.w,by rw [← prod_union,m.union],by rw [← prod_inter,m.inter]⟩
lemma Arrow.prod {f: Y → Z} (hf: Arrow A B f) (ho: IsOpen O):
    Arrow (O ×ˢ A) (O ×ˢ B) (fun x ↦ (x.1,f x.2)):=
  ⟨ho.prod hf.src,continuous_fst.continuousOn.prodMk (hf.cont.comp
    continuous_snd.continuousOn fun _ hx ↦ hx.2),fun _ hx ↦ ⟨hx.1,hf.maps hx.2⟩⟩
lemma act_retract {f: X → Y} {g: Y → X} (hf: Arrow O A f) (hg: Arrow A O g)
    (e: EqOn (f ∘ g) id A) (F: X × ℝ → X) (hF: ContinuousOn F (O ×ˢ univ))
    (hO: ∀ x ∈ O,∀ t,F (x,t) ∈ O)
    (h0: ∀ x ∈ O,F (x,0) = g (f x)) (h1: ∀ x ∈ O,F (x,1) = x):
    Bijective (act hf):=
  ⟨LeftInverse.injective (g:=act hg) (fun x ↦ by rw [act_comp,act_id _ e]),
    RightInverse.surjective (g:=act hg) (fun x ↦ by
      rw [act_comp,act_hom _ (incH hf.src Subset.rfl) F hF hO h0 h1,act_id _ (fun _ _ ↦ rfl)])⟩
lemma prod_star {V: Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C: Set V} {v: V} (ho: IsOpen O) (hc: IsOpen C) (hv: v ∈ C)
    (h: StarConvex ℝ v C): Bijective (act (firstH ho hc)):=by
  let t:=fun x: ℝ ↦ min (max 0 x) 1
  have ht: Continuous t:=by unfold t; fun_prop
  have g: Arrow O (O ×ˢ C) (fun x ↦ (x,v)):=
    ⟨ho,continuousOn_id.prodMk continuousOn_const,fun x hx ↦ ⟨hx,hv⟩⟩
  apply act_retract _ g (fun _ _ ↦ rfl)
    (fun p ↦ (p.1.1,(1 - t p.2) • v + t p.2 • p.1.2)) (by fun_prop)
  · intro x hx s
    exact ⟨hx.1,h hx.2 (sub_nonneg.mpr (min_le_right _ _))
      (le_min (le_max_left _ _) zero_le_one) (sub_add_cancel _ _)⟩
  · simp [t]
  · simp [t]
def SphereH (r: ℕ) (ha: IsOpen A) (z: H A): Prop:=
  pureH r z ∧ ∀ {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] {O: Set X}
    (ho: IsOpen O),PairH r (firstH ho ha) (act (secondH ho ha) z)
lemma SphereH.lift {ha: IsOpen A} {hb: IsOpen B} {z: H B} {f: Y → Z}
    (hf: Arrow A B f) (h: SphereH r hb z)
    (g: ∀ {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] {O: Set X}
      (ho: IsOpen O),Bijective (act (hf.prod ho))):
    SphereH r ha (act hf z):=by
  refine ⟨h.1.act hf,?_⟩
  intro X _ _ O ho
  have e:=(h.2 ho).lift _ (g ho)
  rw [act_comp] at e ⊢
  exact e
def punct (V: Type) [Zero V]: Set V:={x | x ≠ 0}
lemma punct_open (V: Type) [Zero V] [TopologicalSpace V] [T1Space V]: IsOpen (punct V):=
  isClosed_singleton.isOpen_compl
lemma line_sph: ∃ z,SphereH 0 (punct_open ℝ) z:=by
  have m: MV (punct ℝ) (Iio 0) (Ioi 0) ∅:=
    ⟨isOpen_Iio,isOpen_Ioi,by ext x; exact not_iff_not.mp (by simp [punct]),by ext x; simp; grind⟩
  obtain ⟨v,hv,h1,h2⟩:=m.match_res (pure_zero _ 0) (pure_one _)
    (by rw [H_empty (res _ _ _),H_empty (res _ _ (1: H (Ioi (0:ℝ))))])
  refine ⟨v,hv,?_⟩
  intro X _ _ O ho
  have n: MV (O ×ˢ punct ℝ) (O ×ˢ Iio 0) (O ×ˢ Ioi 0) ∅:=by
    simpa using m.prod ho
  have h3:=prod_star ho m.u (show (-1:ℝ) ∈ Iio 0 by simp)
    ((convex_Iio (0:ℝ)).starConvex (by simp))
  have h4:=prod_star ho m.w (show (1:ℝ) ∈ Ioi 0 by simp)
    ((convex_Ioi (0:ℝ)).starConvex (by simp))
  obtain ⟨w,hw,hw1,hw2⟩:=PairH.disjoint (hf:=firstH ho m.o) n h3 h4
  have e: act (secondH ho m.o) v = w:=by
    apply sub_eq_zero.mp
    apply n.zero_0 ((hv.act _).sub hw.pure)
    · rw [map_sub,hw1,res_act]
      exact sub_eq_zero.mpr ((act_comp (incH m.u m.uo) (secondH ho m.u) v).symm.trans
        (by unfold res at h1; rw [h1,map_zero]))
    · rw [map_sub,hw2,res_act]
      exact sub_eq_zero.mpr ((act_comp (incH m.w m.wo) (secondH ho m.w) v).symm.trans
        (by unfold res at h2; rw [h2,map_one]))
  rw [e]
  exact hw
variable {V: Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def beam (V: Type) [Zero V] (a: ℝ): Set (ℝ × V):={x | 0 < a * x.1 ∨ x.2 ≠ 0}
lemma beam_star {a: ℝ} (h: a ≠ 0):
    (a,(0:V)) ∈ beam V a ∧ StarConvex ℝ (a,0) (beam V a):=by
  have ha:=mul_self_pos.mpr h
  refine ⟨.inl ha,?_⟩
  intro x hx s t hs ht he
  rcases eq_or_ne t 0 with e|e
  · have: s = 1:=by linarith
    simp [this,e,beam,ha]
  rcases hx with hx | hx
  · left
    change 0 < a * (s*a+t*x.1)
    have h1:=mul_nonneg hs ha.le
    have h2:=mul_pos (lt_of_le_of_ne ht (Ne.symm e)) hx
    linarith
  · right
    simpa using smul_ne_zero e hx
lemma beam_cover (V: Type) [NormedAddCommGroup V] [NormedSpace ℝ V]:
    MV (punct (ℝ × V)) (beam V 1) (beam V (-1)) (univ ×ˢ punct V):=by
  have ho (a: ℝ): IsOpen (beam V a):=
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).union
      ((punct_open V).preimage continuous_snd)
  refine ⟨ho _,ho _,?_,?_⟩
  · ext ⟨x,y⟩
    simp [beam,punct,Prod.mk_eq_zero]
    grind
  · ext ⟨x,y⟩
    simp [beam,punct]
    grind
lemma sphere_succ {z: H (punct V)} (h: SphereH r (punct_open V) z):
    ∃ u,SphereH (r+1) (punct_open (ℝ × V)) u:=by
  have m:=beam_cover V
  have g: Arrow ((univ: Set ℝ) ×ˢ punct V) (punct V) Prod.snd:=secondH isOpen_univ (punct_open V)
  have e: SphereH r m.t (act g z):=by
    apply SphereH.lift g h
    intro X _ _ O ho
    have j: Arrow (O ×ˢ punct V) (O ×ˢ (univ ×ˢ punct V: Set (ℝ × V)))
        (fun x ↦ (x.1,0,x.2)):=⟨ho.prod (punct_open V),by fun_prop,
          fun x hx ↦ ⟨hx.1,trivial,hx.2⟩⟩
    apply act_retract _ j (fun _ _ ↦ rfl)
      (fun x ↦ (x.1.1,x.2 * x.1.2.1,x.1.2.2)) (by fun_prop)
    · exact fun _ hx _ ↦ ⟨hx.1,trivial,hx.2.2⟩
    · simp
    · simp
  refine ⟨m.D (act g z),m.D_pure e.1,?_⟩
  intro X _ _ O ho
  have n:=m.prod ho
  rw [← n.natural m _ (secondH ho m.u) (secondH ho m.w) (secondH ho m.t)]
  apply PairH.suspend n _ _ (e.2 ho)
  · exact prod_star ho m.u (beam_star one_ne_zero).1 (beam_star one_ne_zero).2
  · exact prod_star ho m.w (beam_star (neg_ne_zero.mpr one_ne_zero)).1
      (beam_star (neg_ne_zero.mpr one_ne_zero)).2
lemma sphere_step [FiniteDimensional ℝ V] (hd: Module.finrank ℝ V = r+1)
     {U: Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      (h: Module.finrank ℝ U = r+1) (s: ∃ z,SphereH r (punct_open U) z):
      ∃ z,SphereH r (punct_open V) z:=by
    obtain ⟨z,hz⟩:=s
    let e:=ContinuousLinearEquiv.ofFinrankEq (hd.trans h.symm)
    have f: Arrow (punct V) (punct U) e:=
      ⟨punct_open _,e.continuous.continuousOn,fun _ hx ↦ (map_ne_zero_iff _ e.injective).mpr hx⟩
    have g: Arrow (punct U) (punct V) e.symm:=
      ⟨punct_open _,e.symm.continuous.continuousOn,
        fun _ hx ↦ (map_ne_zero_iff _ e.symm.injective).mpr hx⟩
    refine ⟨_,SphereH.lift f hz ?_⟩
    intro X _ _ O ho
    apply act_equiv _ (g.prod ho)
    · intro x hx; simp
    · intro x hx; simp
lemma sphere_dim [FiniteDimensional ℝ V] (hd: Module.finrank ℝ V = r+1):
    ∃ z,SphereH r (punct_open V) z:=by
  induction r generalizing V with
  | zero => exact sphere_step hd (by simp) line_sph
  | succ r ih =>
    obtain ⟨z,hz⟩:=ih (V:=E (r+1)) (by simp [E])
    exact sphere_step hd (U:=ℝ × E (r+1)) (by simp [Module.finrank_prod,E]; omega)
      (sphere_succ (V:=E (r+1)) hz)
lemma product_equiv {f: Y → Z} {g: Z → Y} (hf: Arrow A B f) (hg: Arrow B A g)
    (e: EqOn (g ∘ f) id A) (k: EqOn (f ∘ g) id B) (ho: IsOpen O):
    Bijective (act (hf.prod ho)):=by
  apply act_equiv _ (hg.prod ho)
  · exact fun _ hx ↦ Prod.ext rfl (e hx.2)
  · exact fun _ hx ↦ Prod.ext rfl (k hx.2)
lemma SphereH.equiv {ha: IsOpen A} {hb: IsOpen B} {z: H B} {f: Y → Z} {g: Z → Y}
    (hf: Arrow A B f) (hg: Arrow B A g) (e: EqOn (g ∘ f) id A)
    (k: EqOn (f ∘ g) id B) (h: SphereH r hb z): SphereH r ha (act hf z):=
  h.lift hf (fun ho ↦ product_equiv hf hg e k ho)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open MO362233Small
open Complex
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O U: Set X} {N: Set Y} {x: X} {a b: X × X → ℂ} {v w: X → ℂ}
def curv (a: X × X → ℂ) (p: X × X × X):=a (p.2.1,p.2.2) / a (p.1,p.2.2) * a (p.1,p.2.1)
def arcC (a: X × X → ℂ): Cochain X 1:=
  fun s ↦ (log (a (s (vtx 0),s (vtx 1)))).im
def curlC (a: X × X → ℂ): Cochain X 2:=
  fun s ↦ (log (curv a (s (vtx 0),s (vtx 1),s (vtx 2)))).im
def Twist (x: X) (a: X × X → ℂ):=Tendsto (curv a) (𝓝 (x,x,x)) (𝓝 1)
def Flat (O: Set X) (a: X × X → ℂ):=∀ x ∈ O,Twist x a
def Gauge (x: X) (a: X × X → ℂ) (v: X → ℂ):=
  (∀ᶠ y in 𝓝 x,v y ≠ 0) ∧ Tendsto (fun y: X × X ↦ a y * v y.1 / v y.2) (𝓝 (x,x)) (𝓝 1)
def adjust (a: X × X → ℂ) (v: X → ℂ) (y: X × X):=a y * v y.1 / v y.2
def curl (O: Set X) (a: X × X → ℂ): H O:=cls O (curlC a)
lemma box2 {P: X × X → Prop} (h: ∀ᶠ y in 𝓝 (x,x),P y):
    ∃ S,IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S,∀ z ∈ S,P (y,z):=by
  obtain ⟨U,hU,V,hV,k⟩:=mem_nhds_prod_iff.mp h
  exact ⟨_,isOpen_interior,mem_interior_iff_mem_nhds.mpr (inter_mem hU hV),
    fun _ hy _ hz ↦ k ⟨(interior_subset hy).1,(interior_subset hz).2⟩⟩
lemma box3 {P: X × X × X → Prop} (h: ∀ᶠ y in 𝓝 (x,x,x),P y):
    ∃ S,IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S,∀ z ∈ S,∀ w ∈ S,P (y,z,w):=by
  obtain ⟨U,hU,V,hV,k⟩:=mem_nhds_prod_iff.mp h
  obtain ⟨S,hS,hx,l⟩:=box2 (P:=fun y ↦ y ∈ V) hV
  exact ⟨_,isOpen_interior.inter hS,⟨mem_interior_iff_mem_nhds.mpr hU,hx⟩,
    fun _ hy _ hz _ hw ↦ k ⟨interior_subset hy.1,l _ hz.2 _ hw.2⟩⟩
lemma near_log {A: Type} {l: Filter A} {f: A → ℂ} (h: Tendsto f l (𝓝 1)):
    Tendsto (fun y ↦ log (f y)) l (𝓝 0):=log_one ▸ h.clog one_mem_slitPlane
lemma log_eq_near {A: Type} {l: Filter A} {f: A → ℂ} (h: Tendsto f l (𝓝 0)):
    ∀ᶠ y in l,log (exp (f y)) = f y:=by
  have e: Tendsto (fun y ↦ (f y).im) l (𝓝 0):=continuous_im.continuousAt.tendsto.comp h
  filter_upwards [e.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with y hy using log_exp hy.1 hy.2.le
lemma log_mul_near {A: Type} {l: Filter A} {f g: A → ℂ} (h: Tendsto f l (𝓝 1))
    (k: Tendsto g l (𝓝 1)): ∀ᶠ y in l,log (f y * g y) = log (f y) + log (g y):=by
  have hn:=(near_log h).add (near_log k)
  rw [add_zero] at hn
  filter_upwards [log_eq_near hn,h.eventually_ne one_ne_zero,k.eventually_ne one_ne_zero]
    with y hy hf hg
  rwa [exp_add,exp_log hf,exp_log hg] at hy
lemma arc_delta (a: X × X → ℂ) (s: Simplex X 2):
    δ (arcC a) s = (log (a (s (vtx 1),s (vtx 2)))).im -
      (log (a (s (vtx 0),s (vtx 2)))).im + (log (a (s (vtx 0),s (vtx 1)))).im:=by
  rw [δ_apply,Fin.sum_univ_three]
  simp only [arcC,comp_apply]
  simp only [vtx,stdSimplex.map_vertex]
  norm_num
  rw [← sub_eq_add_neg]
  rfl
lemma around_curv (h: Tendsto a (𝓝 (x,x)) (𝓝 1)):
    Twist x a ∧ Van (curlC a - δ (arcC a)) x:=by
  have ha: Tendsto (fun p: X × X × X ↦ a (p.2.1,p.2.2)) (𝓝 (x,x,x)) (𝓝 1):=
    h.comp continuous_snd.continuousAt
  have hb: Tendsto (fun p: X × X × X ↦ a (p.1,p.2.2)) (𝓝 (x,x,x)) (𝓝 1):=
    h.comp (continuous_fst.prodMk continuous_snd.snd).continuousAt
  have hc: Tendsto (fun p: X × X × X ↦ a (p.1,p.2.1)) (𝓝 (x,x,x)) (𝓝 1):=
    h.comp (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have e:=(ha.div hb one_ne_zero).mul hc
  rw [div_one,one_mul] at e
  have f:=((near_log ha).sub (near_log hb)).add (near_log hc)
  rw [sub_zero,add_zero] at f
  obtain ⟨S,hS,hx,k⟩:=box3 ((log_eq_near f).and ((ha.eventually_ne one_ne_zero).and
    ((hb.eventually_ne one_ne_zero).and (hc.eventually_ne one_ne_zero))))
  refine ⟨e,S,hS,hx,fun s _ hs ↦ ?_⟩
  obtain ⟨eq,h1,h2,h3⟩:=k _ (hs (vtx 0)) _ (hs (vtx 1)) _ (hs (vtx 2))
  rw [exp_add,exp_sub,exp_log h1,exp_log h2,exp_log h3] at eq
  rw [Pi.sub_apply,sub_eq_zero,arc_delta]
  exact congrArg Complex.im eq
lemma Gauge.eq (h: Gauge x a v):
    curv (adjust a v) =ᶠ[𝓝 (x,x,x)] curv a:=by
  filter_upwards [continuous_fst.continuousAt.eventually h.1,
    continuous_snd.fst.continuousAt.eventually h.1,
    continuous_snd.snd.continuousAt.eventually h.1] with p h1 h2 h3
  simp only [curv,adjust,div_eq_mul_inv,mul_inv_rev,inv_inv]
  change v p.1 ≠ 0 at h1
  change v p.2.1 ≠ 0 at h2
  change v p.2.2 ≠ 0 at h3
  field_simp
lemma Gauge.twist (h: Gauge x a v): Twist x a:=
  ((around_curv (a:=adjust a v) h.2).1: Tendsto _ _ _).congr' h.eq
lemma Gauge.van (h: Gauge x a v): Van (curlC a - δ (arcC (adjust a v))) x:=by
  obtain ⟨S,hS,hx,k⟩:=box3 h.eq
  obtain ⟨T,hT,hy,l⟩:=(around_curv (a:=adjust a v) h.2).2
  refine ⟨S ∩ T,hS.inter hT,⟨hx,hy⟩,fun s hs ht ↦ ?_⟩
  have e:=l s hs fun t ↦ (ht t).2
  simp only [Pi.sub_apply,curlC] at e ⊢
  rw [← k _ (ht _).1 _ (ht _).1 _ (ht _).1]
  exact e
lemma Flat.cyc (h: Flat O a): δ (curlC a) ∈ V O:=by
  intro x hx
  have h0:=h x hx
  have h1:=h0.comp (show Tendsto (fun p: X × X × X ↦ (p.1,p.1,p.2.2))
    (𝓝 (x,x,x)) (𝓝 (x,x,x)) from
      (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd.snd)).continuousAt)
  obtain ⟨S,hS,he,k⟩:=box3 ((h0.eventually_ne one_ne_zero).and (h1.eventually_ne one_ne_zero))
  have ne (y z: X) (hy: y ∈ S) (hz: z ∈ S): a (y,z) ≠ 0:=by
    have e:=(k y hy y hy z hz).1
    intro hn
    simp [curv,hn] at e
  have hn: ∀ᶠ y in 𝓝 x,a (x,y) ≠ 0:=
    (hS.eventually_mem he).mono fun y hy ↦ ne _ _ he hy
  have hg: Gauge x a (fun y ↦ a (x,y)):=by
    refine ⟨hn,?_⟩
    have hd: Tendsto (fun p: X × X ↦ (x,p)) (𝓝 (x,x)) (𝓝 (x,x,x)):=
      (continuous_const.prodMk continuous_id).continuousAt
    exact (h0.comp hd).congr' (Eventually.of_forall fun p ↦ by
      simp only [comp_apply,curv,div_eq_mul_inv]; ring)
  have e:=V_δ (V_pt.mpr hg.van)
  rw [map_sub,δδ,sub_zero] at e
  exact V_pt.mp e
lemma Flat.pure (h: Flat O a): pureH 2 (curl O a):=⟨_,h.cyc,rfl⟩
lemma Flat.mul (h: Flat O a) (k: Flat O b): Flat O (a*b):=by
  intro x hx
  have e:=(h x hx).mul (k x hx)
  rw [one_mul] at e
  exact e.congr' (Eventually.of_forall fun p ↦ by
    simp only [Pi.mul_apply,curv,div_eq_mul_inv,mul_inv_rev]; ring)
lemma curl_mul (h: Flat O a) (k: Flat O b): curl O (a*b) = curl O a + curl O b:=by
  unfold curl
  rw [← map_add]
  apply cls_eq
  refine V_le_Ex _ _ _ fun x hx ↦ ?_
  obtain ⟨S,hS,he,l⟩:=box3 (log_mul_near (h x hx) (k x hx))
  refine ⟨S,hS,he,fun s _ hs ↦ ?_⟩
  have e:=l _ (hs (vtx 0)) _ (hs (vtx 1)) _ (hs (vtx 2))
  rw [Pi.sub_apply,sub_eq_zero,Pi.add_apply,curlC,curlC,curlC,← Complex.add_im,← e]
  congr 2
  simp only [Pi.mul_apply,curv,div_eq_mul_inv,mul_inv_rev]; ring
lemma curl_zero (h: ∀ x ∈ O,Gauge x a v): curl O a = 0:=by
  exact cls_zero (Ex_open.mpr ⟨arcC (adjust a v),fun x hx ↦ (h x hx).van⟩)
set_option maxHeartbeats 800000 in
lemma Flat.act {f: X → Y} {c: Y × Y → ℂ} (h: Flat N c) (hf: Arrow O N f):
    Flat O (c ∘ Prod.map f f):=by
  intro x hx
  have k:=hf.cont.continuousAt (hf.src.mem_nhds hx)
  have d: Tendsto (fun p: X × X × X ↦ (f p.1,f p.2.1,f p.2.2)) (𝓝 (x,x,x))
      (𝓝 (f x,f x,f x)):=
    have h1: Tendsto (fun p: X × X × X ↦ p.1) (𝓝 (x,x,x)) (𝓝 x):=continuous_fst.continuousAt
    have h2: Tendsto (fun p: X × X × X ↦ p.2.1) (𝓝 (x,x,x)) (𝓝 x):=
      continuous_snd.fst.continuousAt
    have h3: Tendsto (fun p: X × X × X ↦ p.2.2) (𝓝 (x,x,x)) (𝓝 x):=
      continuous_snd.snd.continuousAt
    (k.tendsto.comp h1).prodMk_nhds ((k.tendsto.comp h2).prodMk_nhds (k.tendsto.comp h3))
  have e: Tendsto (curv c) (𝓝 (f x,f x,f x)) (𝓝 1):=h _ (hf.maps hx)
  have z: curv (c ∘ Prod.map f f) =
      curv c ∘ (fun p: X × X × X ↦ (f p.1,f p.2.1,f p.2.2)):=rfl
  unfold Twist
  rw [z]
  exact e.comp d
lemma act_curl {f: X → Y} {c: Y × Y → ℂ} (h: Flat N c) (hf: Arrow O N f):
    act hf (curl N c) = curl O (c ∘ Prod.map f f):=act_cls hf h.cyc
lemma Gauge.mul (h: Gauge x a v) (k: Gauge x b w): Gauge x (a*b) (v*w):=by
  refine ⟨(h.1.and k.1).mono fun y hy ↦ mul_ne_zero hy.1 hy.2,?_⟩
  have e:=h.2.mul k.2
  rw [one_mul] at e
  exact e.congr' (Eventually.of_forall fun p ↦ by
    simp only [Pi.mul_apply,div_eq_mul_inv,mul_inv_rev]; ring)
lemma Gauge.div (h: Gauge x a v) (k: Gauge x b w): Gauge x (a/b) (v/w):=by
  refine ⟨(h.1.and k.1).mono fun y hy ↦ div_ne_zero hy.1 hy.2,?_⟩
  have e:=h.2.div k.2 one_ne_zero
  rw [div_one] at e
  exact e.congr' (Eventually.of_forall fun p ↦ by
    simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev,inv_inv]; ring)
lemma curl_compare (ha: Flat O a) (hb: Flat O b) (h: ∀ x ∈ O,Gauge x (a/b) v):
    curl O a = curl O b:=by
  have hd: Flat O (a/b):=fun x hx ↦ (h x hx).twist
  have e: curl O a = curl O (a/b*b):=by
    apply cls_eq
    refine V_le_Ex _ _ _ fun x hx ↦ ?_
    obtain ⟨S,hS,he,l⟩:=box3 ((hb x hx).eventually_ne one_ne_zero)
    have ne (y z: X) (hy: y ∈ S) (hz: z ∈ S): b (y,z) ≠ 0:=by
      have t:=l y hy y hy z hz
      intro hn
      simp [curv,hn] at t
    refine ⟨S,hS,he,fun s _ hs ↦ ?_⟩
    simp only [Pi.sub_apply,curlC,curv,Pi.mul_apply,Pi.div_apply,
      div_mul_cancel₀ _ (ne _ _ (hs _) (hs _)),sub_self]
  rw [e,curl_mul hd hb,curl_zero h,zero_add]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open MO362233Small Complex
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y] {O: Set X} {A: Set Y}
variable {p q: ℕ} {x: H O}
def phaseArc:=arcC fun y: ℂ × ℂ ↦ y.2 / y.1
lemma phase_cyc: δ phaseArc ∈ V (punct ℂ):=by
  intro x hx
  change x ≠ 0 at hx
  have h: Tendsto (fun y: ℂ × ℂ ↦ y.2 / y.1) (𝓝 (x,x)) (𝓝 1):=
    (div_self hx) ▸ continuous_snd.continuousAt.tendsto.div continuous_fst.continuousAt hx
  obtain ⟨U,hU,hxU,k⟩:=(around_curv h).2
  refine ⟨_,hU.inter (punct_open ℂ),⟨hxU,hx⟩,fun s hs ht ↦ ?_⟩
  have e:=k s hs fun t ↦ (ht t).1
  rw [Pi.sub_apply,sub_eq_zero] at e
  rw [phaseArc,← e,curlC,curv]
  have hn (t): s t ≠ 0:=(ht t).2
  rw [show s (vtx 2) / s (vtx 1) / (s (vtx 2) / s (vtx 0)) * (s (vtx 1) / s (vtx 0)) = 1 by
    field_simp [hn],log_one,zero_im]
def winding: H (punct ℂ):=cls _ phaseArc
lemma value_eq {a: Cochain X 0} (ha: a ∈ V O) {x: X} (hx: x ∈ O):
    a (fun _ ↦ x) = 0:=by
  obtain ⟨_,_,e,g⟩:=ha x hx
  exact g _ continuous_const (fun _ ↦ e)
lemma diff_eval (v: X → ℝ) (s: Simplex X 1):
    δ (fun u: Simplex X 0 ↦ v (u (vtx 0))) s = v (s (vtx 1)) - v (s (vtx 0)):=by
  rw [δ_apply,Fin.sum_univ_two]
  simp only [comp_apply,vtx,stdSimplex.map_vertex]
  norm_num
  rw [← sub_eq_add_neg]
lemma winding_ne: winding ≠ 0:=by
  intro h
  obtain ⟨b,hb⟩:=Ex_open.mp ((cls_zero_iff phase_cyc).mp h)
  let f:=fun x: E 1 ↦ exp (x 0 * I)
  have hf: Continuous f:=by unfold f; fun_prop
  let c: Cochain (E 1) 0:=fun u ↦ u (vtx 0) 0
  have ht: pull f phaseArc - δ c ∈ V univ:=by
    intro x _
    have hg: Tendsto (fun y: E 1 × E 1 ↦ (y.2 0: ℂ) * I - y.1 0 * I)
        (𝓝 (x,x)) (𝓝 0):=by
      simpa using (show Continuous (fun y: E 1 × E 1 ↦ (y.2 0: ℂ) * I - y.1 0 * I)
        by fun_prop).continuousAt (x:=(x,x)) |>.tendsto
    obtain ⟨S,hS,he,k⟩:=box2 (log_eq_near hg)
    refine ⟨_,hS,he,fun s _ hs ↦ ?_⟩
    rw [Pi.sub_apply,sub_eq_zero]
    change (log (f (s (vtx 1)) / f (s (vtx 0)))).im = _
    rw [diff_eval (fun u: E 1 ↦ u 0),show f (s (vtx 1)) / f (s (vtx 0)) =
        exp ((s (vtx 1) 0: ℂ)*I - s (vtx 0) 0 * I) by rw [exp_sub],
      k _ (hs _) _ (hs _)]
    simp
  have hs: pull f (phaseArc - δ b) ∈ V univ:=
    V_sub (V_pull hb isOpen_univ hf.continuousOn) fun _ hx ↦ ⟨hx,exp_ne_zero _⟩
  have he:=sub_mem ht hs
  rw [map_sub (pull f),sub_sub_sub_cancel_left,← δ_pull,← map_sub] at he
  have eq:=value_eq (O:=univ) (a:=_ - _) (contr (Cy_open.mpr he))
    (x:=fun _ ↦ 2 * Real.pi) trivial
  change b (fun _ ↦ exp (↑(2 * Real.pi) * I)) - 2 * Real.pi -
    (b (fun _ ↦ exp (↑(0:ℝ) * I)) - 0) = 0 at eq
  simp [exp_two_pi_mul_I] at eq
lemma H_ne {x: X} (hx: x ∈ O): (1: H O) ≠ 0:=by
  intro h
  exact one_ne_zero (value_eq ((cls_zero_iff one_cy).mp h) hx)
lemma H_pt_zero {x: H (univ: Set Unit)} (hx: pureH (p+1) x): x = 0:=by
  obtain ⟨a,ha,rfl⟩:=hx
  have h: a = (fun _ ↦ a (fun _ ↦ ())):=
    funext fun s ↦ congrArg a (Subsingleton.elim _ _)
  rw [h] at ha ⊢
  exact cls_zero (const_Ex () _ (Cy_open.mpr ha))
lemma H_pt_scalar {x: H (univ: Set Unit)} (hx: pureH 0 x): ∃ r: ℝ,x = r • 1:=by
  obtain ⟨a,ha,rfl⟩:=hx
  refine ⟨a (fun _ ↦ ()),?_⟩
  change _ = _ • cls _ one
  rw [← map_smul]
  congr 1
  funext s
  simp [one,show s = (fun _ ↦ ()) from Subsingleton.elim _ _]
lemma SphereH.pt {ha: IsOpen A} {z: H A} (hz: SphereH p ha z):
    PairH p (show Arrow A (univ: Set Unit) (fun _ ↦ ()) from
      ⟨ha,continuousOn_const,fun _ _ ↦ trivial⟩) z:=by
  have h: Arrow A (univ ×ˢ A: Set (Unit × Y)) (fun y ↦ ((),y)):=
    ⟨ha,by fun_prop,fun _ hx ↦ ⟨trivial,hx⟩⟩
  have e:=secondH (isOpen_univ (X:=Unit)) ha
  have k:=(hz.2 isOpen_univ).lift h (act_equiv h e (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  rw [act_comp,act_id _ (fun _ _ ↦ rfl)] at k
  exact k
lemma SphereH.span {ha: IsOpen A} {z a: H A} (hz: SphereH (p+1) ha z)
    (h: pureH (q+1) a):
    (q ≠ p → a = 0) ∧ ∃ r: ℝ,a = r • z:=by
  obtain ⟨x,b,hx,hb,rfl⟩:=hz.pt.span h
  rw [H_pt_zero hx,map_zero,zero_add]
  rcases hb with ⟨k,e,hk⟩|rfl
  · cases k with
    | zero =>
      obtain ⟨r,rfl⟩:=H_pt_scalar hk
      exact ⟨fun hn ↦ by omega,r,by rw [map_smul,map_one,mul_smul_comm,mul_one]⟩
    | succ k => rw [H_pt_zero hk,map_zero,mul_zero]; exact ⟨fun _ ↦ rfl,0,by simp⟩
  · rw [map_zero,mul_zero]; exact ⟨fun _ ↦ rfl,0,by simp⟩
lemma Grade.smul {p q: ℕ} (h: Grade p q x) (r: ℝ): Grade p q (r • x):=by
  rcases h with ⟨k,e,hk⟩|rfl
  · exact .inl ⟨k,e,hk.smul r⟩
  · exact .inr (smul_zero _)
lemma SphereH.scale {ha: IsOpen A} {z: H A} (hz: SphereH p ha z) {r: ℝ} (hr: r ≠ 0):
    SphereH p ha (r • z):=by
  refine ⟨hz.1.smul _,?_⟩
  intro X _ _ O ho
  have h:=hz.2 ho
  rw [map_smul]
  refine ⟨h.pure.smul _,?_,?_⟩
  · intro n y hy
    obtain ⟨x,b,hx,hb,rfl⟩:=h.span hy
    exact ⟨x,r⁻¹ • b,hx,hb.smul _,by
      rw [map_smul,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ hr]⟩
  · intro n x b hx hb he
    have k:=h.ind hx (hb.smul r) (by rwa [map_smul,mul_smul_comm,← smul_mul_assoc])
    exact ⟨k.1,(smul_eq_zero.mp k.2).resolve_left hr⟩
lemma SphereH.other {ha: IsOpen A} {z a: H A} (hz: SphereH (p+1) ha z)
    (h: pureH (p+1) a) (e: a ≠ 0): SphereH (p+1) ha a:=by
  obtain ⟨r,rfl⟩:=(hz.span h).2
  exact hz.scale (fun hr ↦ e (by rw [hr,zero_smul]))
lemma winding_sphere: SphereH 1 (punct_open ℂ) winding:=by
  obtain ⟨z,hz⟩:=sphere_dim (V:=ℂ) (r:=1) Complex.finrank_real_complex
  exact hz.other ⟨_,phase_cyc,rfl⟩ winding_ne
lemma phase_act {f: X → ℂ} (h: Arrow O (punct ℂ) f):
    act h winding = cls O (arcC fun y ↦ f y.2 / f y.1):=act_cls h phase_cyc
lemma gauge_sub {v w: X → ℂ} {a: X × X → ℂ}
    (hv: ∀ x ∈ O,Gauge x a v) (hw: ∀ x ∈ O,Gauge x a w)
    (h: Arrow O (punct ℂ) (w/v)):
    cls O (arcC (adjust a v) - arcC (adjust a w)) = act h winding:=by
  rw [phase_act]
  apply cls_eq
  refine V_le_Ex _ _ _ fun x hx ↦ ?_
  have ht:=h.cont.continuousAt (h.src.mem_nhds hx)
  have hn: (w/v) x ≠ 0:=h.maps hx
  have hm:=(ht.tendsto.comp (continuous_snd.continuousAt (x:=(x,x)))).div
    (ht.tendsto.comp continuous_fst.continuousAt) hn
  rw [div_self hn] at hm
  obtain ⟨S,hS,he,k⟩:=box2 ((log_mul_near (hw x hx).2 hm).and
    ((continuous_fst.continuousAt.eventually (hw x hx).1).and
    ((continuous_snd.continuousAt.eventually (hw x hx).1).and
    ((continuous_fst.continuousAt.eventually (hv x hx).1).and
    (continuous_snd.continuousAt.eventually (hv x hx).1)))))
  refine ⟨_,hS,he,fun s _ hs ↦ ?_⟩
  obtain ⟨eq,h1,h2,h3,h4⟩:=k _ (hs (vtx 0)) _ (hs (vtx 1))
  simp only [comp_apply,Pi.div_apply] at eq h1 h2 h3 h4
  simp only [Pi.sub_apply,arcC,adjust,Pi.div_apply]
  have e:=congrArg Complex.im eq
  rw [add_im] at e
  rw [show a (s (vtx 0),s (vtx 1)) * v (s (vtx 0)) / v (s (vtx 1)) =
    a (s (vtx 0),s (vtx 1)) * w (s (vtx 0)) / w (s (vtx 1)) *
      (w (s (vtx 1)) / v (s (vtx 1)) / (w (s (vtx 0)) / v (s (vtx 0)))) by field_simp,
    e,add_sub_cancel_left,sub_self]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O U W T: Set X} {A B C E: Set Y} {p: ℕ}
variable {e: Cochain X 2} {z: Cochain Y 1} {f: Y → X}
abbrev Trio (X Y: Type) (p: ℕ):=Cochain X p × Cochain X (p+1) × Cochain Y p
def germ3 (O: Set X) (A: Set Y) (p: ℕ): Submodule ℝ (Trio X Y p):=
  (V O).prod ((V O).prod (V A))
def d3 (f: Y → X) (e: Cochain X 2) (z: Cochain Y 1) (p: ℕ):
    Trio X Y p →ₗ[ℝ] Trio X Y (p+1) where
  toFun t:=(-δ t.1,δ t.2.1 + cu (p+2) e t.1,
    pull f t.2.1 + cu (p+1) z (pull f t.1) - δ t.2.2)
  map_add' a b:=by simp; constructor <;> abel <;> trivial
  map_smul' r a:=by simp [smul_neg,smul_add,smul_sub]
def d0 (f: Y → X): Cochain X 0 →ₗ[ℝ] Trio X Y 0 where
  toFun a:=(0,δ a,pull f a)
  map_add' a b:=by simp
  map_smul' r a:=by simp
structure Dta (O: Set X) (A: Set Y) (f: Y → X) (e: Cochain X 2)
    (z: Cochain Y 1): Prop where
  arr: Arrow A O f
  cy: δ e ∈ V O
  prim: δ z - pull f e ∈ V A
lemma Arrow.van (h: Arrow A O f) {a: Cochain X p} (ha: a ∈ V O):
    pull f a ∈ V A:=
  V_sub (V_pull ha h.src h.cont) fun _ hx ↦ ⟨hx,h.maps hx⟩
lemma Arrow.d0 {a: Cochain X 0} (h: Arrow A O f) (ha: a ∈ V O):
    d0 f a ∈ germ3 O A 0:=⟨zero_mem _,V_δ ha,h.van ha⟩
lemma Arrow.d3 {t: Trio X Y p} (h: Arrow A O f) (ht: t ∈ germ3 O A p):
    d3 f e z p t ∈ germ3 O A (p+1):=
  ⟨neg_mem (V_δ ht.1),add_mem (V_δ ht.2.1) (V_cur _ ht.1),
    sub_mem (add_mem (h.van ht.2.1) (V_cur _ (h.van ht.1))) (V_δ ht.2.2)⟩
lemma Dta.sq (h: Dta O A f e z) (t: Trio X Y p):
    d3 f e z _ (d3 f e z p t) ∈ germ3 O A (p+2):=by
  change (-δ (-δ t.1),δ (δ t.2.1 + cu (p+2) e t.1) + cu (p+3) e (-δ t.1),
    pull f (δ t.2.1 + cu (p+2) e t.1) + cu (p+2) z (pull f (-δ t.1)) -
      δ (pull f t.2.1 + cu (p+1) z (pull f t.1) - δ t.2.2)) ∈ _
  rw [map_neg,δδ,neg_zero,neg_zero,map_add δ,δδ,zero_add,δ_cu (by omega) e]
  simp only [even_two.neg_one_pow,one_smul,map_neg,add_neg_cancel_right,map_add,map_sub,δδ,
    sub_zero,δ_cu (show p+1 = 1+p by omega) z,pow_one,neg_smul,δ_pull,pull_cu]
  refine ⟨zero_mem _,V_cul h.cy _,?_⟩
  have hz:=V_cul (n:=p+2) h.prim (pull f t.1)
  rw [map_sub,LinearMap.sub_apply] at hz
  dsimp only
  apply (show ∀ a b: Cochain Y (p+2),a = b → b ∈ V A → a ∈ V A from
    fun a b h ↦ h.symm ▸ id) _ _ _ (neg_mem hz)
  abel
lemma d3_d0 (a: Cochain X 0): d3 f e z _ (d0 f a) = 0:=by
  simp [d3,d0,δδ,δ_pull]
structure ConeExact (O: Set X) (A: Set Y) (f: Y → X) (e: Cochain X 2)
    (z: Cochain Y 1): Prop extends Dta O A f e z where
  init: ∀ a,d0 f a ∈ germ3 O A 0 → a ∈ V O
  start: ∀ t,d3 f e z 0 t ∈ germ3 O A 1 → ∃ a,t - d0 f a ∈ germ3 O A 0
  step: ∀ {p} t,d3 f e z (p+1) t ∈ germ3 O A (p+2) →
    ∃ s,t - d3 f e z p s ∈ germ3 O A (p+1)
lemma mono3 (h: U ⊆ O) (k: B ⊆ A) {t: Trio X Y p} (ht: t ∈ germ3 O A p):
    t ∈ germ3 U B p:=
  ⟨V_mono h ht.1,V_mono h ht.2.1,V_mono k ht.2.2⟩
lemma MV.van3 (m: MV O U W T) (n: MV A B C E) {t: Trio X Y p}
    (hu: t ∈ germ3 U B p) (hw: t ∈ germ3 W C p): t ∈ germ3 O A p:=
  ⟨m.van hu.1 hw.1,m.van hu.2.1 hw.2.1,n.van hu.2.2 hw.2.2⟩
lemma ConeExact.extend (h: ConeExact T E f e z) (h': Dta O A f e z)
    {t: Trio X Y p} (ht: d3 f e z p t ∈ germ3 T E (p+1)):
    ∃ s,d3 f e z p s ∈ germ3 O A (p+1) ∧ t - s ∈ germ3 T E p:=by
  cases p with
  | zero =>
    obtain ⟨a,ha⟩:=h.start _ ht
    exact ⟨_,by rw [d3_d0]; exact zero_mem _,ha⟩
  | succ p =>
    obtain ⟨a,ha⟩:=h.step _ ht
    exact ⟨_,h'.sq a,ha⟩
variable [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
lemma MV.glue3 (m: MV O U W T) (n: MV A B C E) {t s: Trio X Y p}
    (h: t - s ∈ germ3 T E p):
    ∃ b,b - t ∈ germ3 U B p ∧ b - s ∈ germ3 W C p:=by
  obtain ⟨a,ha,ka⟩:=m.glue (a:=t.1) (b:=s.1) h.1
  obtain ⟨b,hb,kb⟩:=m.glue (a:=t.2.1) (b:=s.2.1) h.2.1
  obtain ⟨c,hc,kc⟩:=n.glue (a:=t.2.2) (b:=s.2.2) h.2.2
  exact ⟨(a,b,c),⟨ha,hb,hc⟩,ka,kb,kc⟩
lemma ConeExact.union (m: MV O U W T) (n: MV A B C E) (d: Dta O A f e z)
    (h: ConeExact U B f e z) (k: ConeExact W C f e z) (l: ConeExact T E f e z):
    ConeExact O A f e z:=by
  refine ⟨d,fun a ha ↦ m.van (h.init a (mono3 m.uo n.uo ha))
    (k.init a (mono3 m.wo n.wo ha)),?_,?_⟩
  · intro t ht
    obtain ⟨a,ha⟩:=h.start t (mono3 m.uo n.uo ht)
    obtain ⟨b,hb⟩:=k.start t (mono3 m.wo n.wo ht)
    have he:=sub_mem (mono3 m.tw n.tw hb) (mono3 m.tu n.tu ha)
    rw [sub_sub_sub_cancel_left,← map_sub] at he
    obtain ⟨c,hc,kc⟩:=m.glue (l.init _ he)
    refine ⟨c,m.van3 n ?_ ?_⟩
    · have g:=sub_mem ha (h.arr.d0 hc)
      rwa [map_sub,sub_sub_sub_cancel_right] at g
    · have g:=sub_mem hb (k.arr.d0 kc)
      rwa [map_sub,sub_sub_sub_cancel_right] at g
  · intro p t ht
    obtain ⟨a,ha⟩:=h.step t (mono3 m.uo n.uo ht)
    obtain ⟨b,hb⟩:=k.step t (mono3 m.wo n.wo ht)
    have he:=sub_mem (mono3 m.tw n.tw hb) (mono3 m.tu n.tu ha)
    rw [sub_sub_sub_cancel_left,← map_sub] at he
    obtain ⟨u,hu,ku⟩:=l.extend d he
    rw [sub_right_comm] at ku
    obtain ⟨c,hc,kc⟩:=m.glue3 n ku
    refine ⟨c,m.van3 n ?_ ?_⟩
    · have g:=sub_mem ha (sub_mem (h.arr.d3 (e:=e) (z:=z) hc) (mono3 m.uo n.uo hu))
      rw [map_sub,map_sub] at g
      convert g using 1
      abel
    · have g:=sub_mem hb (k.arr.d3 (e:=e) (z:=z) kc)
      rwa [map_sub,sub_sub_sub_cancel_right] at g
lemma Arrow.part (h: Arrow A O f) (hu: IsOpen U):
    Arrow (A ∩ f ⁻¹' U) U f:=
  ⟨h.cont.isOpen_inter_preimage h.src hu,h.cont.mono inter_subset_left,fun _ hx ↦ hx.2⟩
lemma Dta.part (h: Dta O A f e z) (hu: IsOpen U) (huo: U ⊆ O):
    Dta U (A ∩ f ⁻¹' U) f e z:=
  ⟨h.arr.part hu,V_mono huo h.cy,V_mono inter_subset_left h.prim⟩
lemma ConeExact.cover {ι: Type} (d: Dta O A f e z) (ho: IsOpen O) (s: Finset ι)
    (F: ι → Set X) (op: ∀ i,IsOpen (F i)) (cov: O ⊆ ⋃ i ∈ s,F i)
    (good: ∀ i ∈ s,∀ U,IsOpen U → U ⊆ O → U ⊆ F i → ConeExact U (A ∩ f ⁻¹' U) f e z):
    ConeExact O A f e z:=by
  classical
  suffices aux: ∀ U,IsOpen U → U ⊆ O → U ⊆ ⋃ i ∈ s,F i →
      ConeExact U (A ∩ f ⁻¹' U) f e z by
    have e:=aux O ho Subset.rfl cov
    rwa [inter_eq_self_of_subset_left (show A ⊆ f ⁻¹' O from d.arr.maps)] at e
  clear cov
  induction s using Finset.induction_on with
  | empty =>
    intro U hu huo hc
    simp at hc
    subst U
    simp only [preimage_empty,inter_empty]
    have van {p} (t: Trio X Y p): t ∈ germ3 ∅ ∅ p:=
      ⟨fun x hx ↦ hx.elim,fun x hx ↦ hx.elim,fun x hx ↦ hx.elim⟩
    exact ⟨⟨⟨isOpen_empty,continuousOn_empty f,mapsTo_empty _ _⟩,fun x hx ↦ hx.elim,
      fun x hx ↦ hx.elim⟩,fun a _ x hx ↦ hx.elim,fun t _ ↦ ⟨0,van _⟩,fun t _ ↦ ⟨0,van _⟩⟩
  | @insert i s _ ih =>
    intro U hu huo hc
    let W:=U ∩ ⋃ j ∈ s,F j
    have hw: IsOpen W:=hu.inter (isOpen_biUnion fun j _ ↦ op j)
    have hk: W ⊆ O:=inter_subset_left.trans huo
    have m: MV U (U ∩ F i) W (W ∩ F i):=by
      simp only [Finset.set_biUnion_insert] at hc
      refine ⟨hu.inter (op i),hw,?_,?_⟩ <;> unfold W <;> grind
    have n: MV (A ∩ f ⁻¹' U) (A ∩ f ⁻¹' (U ∩ F i)) (A ∩ f ⁻¹' W)
        (A ∩ f ⁻¹' (W ∩ F i)):=
      ⟨(d.arr.part m.u).src,(d.arr.part hw).src,by rw [← inter_union_distrib_left,
        ← preimage_union,m.union],by rw [inter_inter_inter_comm,inter_self,← preimage_inter,m.inter]⟩
    have g:=good i (Finset.mem_insert_self i s)
    exact ConeExact.union m n (d.part hu huo) (g _ m.u (m.uo.trans huo) inter_subset_right)
      (ih (fun j hj ↦ good j (Finset.mem_insert_of_mem hj)) W hw hk inter_subset_right)
      (g _ m.t (m.toO.trans huo) inter_subset_right)
lemma ConeExact.ker1 (h: ConeExact O A f e z) {x: H O}
    (hx: pureH 1 x) (he: act h.arr x = 0): x = 0:=by
  obtain ⟨a,ha,rfl⟩:=hx
  rw [act_cls _ ha,cls_zero_iff (h.arr.cyc ha)] at he
  obtain ⟨c,hc⟩:=Ex_open.mp he
  obtain ⟨b,hb⟩:=h.start (0,a,c) ⟨by simp [d3],by simpa [d3] using ha,
    by simpa [d3] using hc⟩
  exact cls_zero (Ex_open.mpr ⟨b,hb.2.1⟩)
lemma ConeExact.ker (h: ConeExact O A f e z) {x: H O}
    (hx: pureH (p+2) x) (he: act h.arr x = 0):
    ∃ y,pureH p y ∧ x = cls O e * y:=by
  obtain ⟨a,ha,rfl⟩:=hx
  rw [act_cls _ ha,cls_zero_iff (h.arr.cyc ha)] at he
  obtain ⟨c,hc⟩:=Ex_open.mp he
  obtain ⟨⟨b,v,w⟩,hb⟩:=h.step (p:=p) (0,a,c) ⟨by simp [d3],by simpa [d3] using ha,
    by simpa [d3] using hc⟩
  have hy: δ b ∈ V O:=by simpa [d3] using hb.1
  refine ⟨_,⟨b,hy,rfl⟩,?_⟩
  rw [cls_mul (r:=p+2) (by omega) h.cy hy]
  apply cls_eq
  exact Ex_open.mpr ⟨v,by rw [sub_sub,add_comm _ (δ v)]; exact hb.2.1⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O: Set X} {A: Set Y} {p: ℕ}
variable {e: Cochain X 2} {z: Cochain Y 1} {f: Y → X} {v: Cochain X 1}
structure TrivDta (O: Set X) (A: Set Y) (f: Y → X) (e: Cochain X 2)
    (z: Cochain Y 1) (v: Cochain X 1): Prop extends Dta O A f e z where
  hv: δ v - e ∈ V O
  hp: PairH 1 arr (cls A (z - pull f v))
lemma TrivDta.vcy (d: TrivDta O A f e z v): δ (z - pull f v) ∈ V A:=by
  have h:=sub_mem d.prim (d.arr.van d.hv)
  rwa [map_sub,sub_sub_sub_cancel_right,← δ_pull,← map_sub] at h
lemma TrivDta.ex (d: TrivDta O A f e z v)
    {b: Cochain X p} {a: Cochain X (p+1)} {c: Cochain Y p}
    (ht: d3 f e z p (b,a,c) ∈ germ3 O A (p+1)):
    b ∈ Ex O univ p ∧ a + cu (p+1) v b ∈ Ex O univ (p+1):=by
  have hb: δ b ∈ V O:=neg_mem_iff.mp ht.1
  have ha: δ a + cu (p+2) e b ∈ V O:=ht.2.1
  have hc: pull f a + cu (p+1) z (pull f b) - δ c ∈ V A:=ht.2.2
  have h: δ (a + cu (p+1) v b) ∈ V O:=by
    rw [map_add,δ_cu (by omega),pow_one,neg_smul,one_smul]
    have g:=V_cul (n:=p+2) d.hv b
    rw [map_sub,LinearMap.sub_apply] at g
    convert sub_mem (add_mem ha g) (V_cur (n:=p+2) v hb) using 1
    abel
  have hi:=d.hp.ind (show pureH (p+1) _ from ⟨_,h,rfl⟩) (b:=cls O b) (.inl ⟨p,rfl,b,hb,rfl⟩)
  have k:=hi (by
    rw [act_cls _ h,act_cls _ hb,cls_mul (r:=p+1) (by omega) d.vcy (d.arr.cyc hb),← map_add]
    apply cls_zero
    apply Ex_open.mpr
    simp only [map_add,pull_cu,map_sub,LinearMap.sub_apply]
    refine ⟨c,?_⟩
    convert hc using 1
    abel)
  exact ⟨(cls_zero_iff hb).mp k.2,(cls_zero_iff h).mp k.1⟩
lemma TrivDta.trim (d: TrivDta O A f e z v)
    (u: Cochain X p) (w: Cochain X (p+1)) (c: Cochain Y p):
    (-δ u,δ w + cu (p+2) v (δ u),
      pull f w + cu (p+1) (z - pull f v) (pull f u) - δ c) -
      d3 f e z p (u,w - cu (p+1) v u,c) ∈ germ3 O A (p+1):=by
  refine ⟨by simp [d3],?_,?_⟩
  · simp only [d3,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_sub,Prod.fst_sub,map_sub,
      δ_cu (show p+1=1+p by omega),pow_one,neg_smul,one_smul]
    have g:=V_cul (n:=p+2) d.hv u
    rw [map_sub,LinearMap.sub_apply] at g
    convert g using 1
    abel <;> rfl
  · simp only [d3,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_sub,map_sub,pull_cu,LinearMap.sub_apply]
    convert (zero_mem (V A: Submodule ℝ (Cochain Y (p+1)))) using 1
    abel <;> rfl
lemma TrivDta.step (d: TrivDta O A f e z v)
    (t: Trio X Y (p+1)) (ht: d3 f e z (p+1) t ∈ germ3 O A (p+2)):
    ∃ s,t - d3 f e z p s ∈ germ3 O A (p+1):=by
  obtain ⟨b,a,c⟩:=t
  obtain ⟨hb,ha⟩:=d.ex ht
  obtain ⟨u,hu⟩:=Ex_open.mp hb
  obtain ⟨w,hw⟩:=Ex_open.mp ha
  let s:=(-u,w - cu (p+1) v (-u),(0: Cochain Y p))
  suffices aux: ∀ t: Trio X Y (p+1),d3 f e z _ t ∈ germ3 O A (p+2) →
      t.1 ∈ V O → t.2.1 ∈ V O → ∃ s,t - d3 f e z p s ∈ germ3 O A (p+1) by
    have g:=sub_mem ht (d.sq s)
    rw [← map_sub] at g
    have k:=d.trim (-u) w 0
    have h₁: b - -δ (-u) ∈ V O:=by simpa using hu
    have h₂: a - (δ w + cu (p+2) v (δ (-u))) ∈ V O:=by
      rw [map_neg,map_neg]
      have l:=V_cur (n:=p+2) v hu
      rw [map_sub] at l
      convert sub_mem hw l using 1
      abel
    obtain ⟨r,hr⟩:=aux _ g (by
      have h:=add_mem h₁ (show -δ (-u) - (d3 f e z p s).1 ∈ V O from k.1)
      rwa [sub_add_sub_cancel] at h) (by
      have h:=add_mem h₂ (show δ w + cu (p+2) v (δ (-u)) - (d3 f e z p s).2.1 ∈ V O from k.2.1)
      rwa [sub_add_sub_cancel] at h)
    exact ⟨s+r,by rwa [map_add,← sub_sub]⟩
  rintro ⟨b,a,c⟩ h hb ha
  have hc: δ c ∈ V A:=by
    have g:=sub_mem (add_mem (d.arr.van ha) (V_cur (n:=p+2) z (d.arr.van hb)))
      (show pull f a + cu (p+2) z (pull f b) - δ c ∈ V A from h.2.2)
    rwa [sub_sub_cancel] at g
  obtain ⟨_,y,⟨w,hw,rfl⟩,hy,he⟩:=d.hp.span (show pureH (p+1) _ from ⟨c,hc,rfl⟩)
  obtain ⟨u,hu,rfl⟩: pureH p y:=hy.of_le (by omega)
  rw [act_cls _ hw,act_cls _ hu,cls_mul (r:=p+1) (by omega) d.vcy (d.arr.cyc hu),
    ← map_add,← sub_eq_zero,← map_sub] at he
  have hh:=add_mem (d.arr.cyc hw) (cu_cy (r:=p+1) (by omega) d.vcy (d.arr.cyc hu))
  obtain ⟨r,hr⟩:=Ex_open.mp ((cls_zero_iff (by rw [map_sub,map_add]; exact sub_mem hh hc)).mp he)
  refine ⟨(u,w - cu (p+1) v u,r),?_⟩
  apply (show ∀ t x y: Trio X Y (p+1),x-y ∈ germ3 O A (p+1) →
    t-x ∈ germ3 O A (p+1) → t-y ∈ germ3 O A (p+1) from
      fun t x y h k ↦ by simpa using add_mem k h) _ _ _ (d.trim u w r)
  refine ⟨sub_mem hb (neg_mem hu),sub_mem ha (add_mem hw (V_cur v hu)),?_⟩
  change c - (_ - δ r) ∈ V A
  convert neg_mem hr using 1
  abel
lemma TrivDta.exact (d: TrivDta O A f e z v): ConeExact O A f e z:=by
  refine ⟨d.toDta,?_,?_,fun t ht ↦ d.step t ht⟩
  · intro a ha
    have hc: δ a ∈ V O:=ha.2.1
    apply (cls_zero_iff hc).mp
    apply d.hp.inj ⟨_,hc,rfl⟩
    rw [act_cls _ hc]
    exact cls_zero (p:=0) ha.2.2
  rintro ⟨b,a,c⟩ ht
  obtain ⟨hb,ha⟩:=d.ex ht
  change b ∈ V O at hb
  obtain ⟨w,hw⟩:=Ex_open.mp ha
  have ha': a - δ w ∈ V O:=by
    convert sub_mem hw (V_cur (n:=1) v hb) using 1
    abel
  have hc: δ (c - pull f w) ∈ V A:=by
    rw [map_sub,δ_pull]
    have k: pull f a + cu 1 z (pull f b) - δ c ∈ V A:=ht.2.2
    have g:=d.arr.van ha'
    rw [map_sub] at g
    convert sub_mem (add_mem g (V_cur (n:=1) z (d.arr.van hb))) k using 1
    abel
  obtain ⟨_,y,⟨u,hu,rfl⟩,hy,he⟩:=d.hp.span (show pureH 0 _ from ⟨_,hc,rfl⟩)
  have h: y = 0:=by rcases hy with ⟨q,h,_⟩|h; omega; exact h
  rw [h,map_zero,mul_zero,add_zero,act_cls _ hu,eq_comm,← sub_eq_zero,← map_sub] at he
  have e:=(cls_zero_iff (by rw [map_sub]; exact sub_mem hc (d.arr.cyc hu))).mp he
  refine ⟨w+u,by simpa [d0] using hb,?_,?_⟩
  · change a - δ (w+u) ∈ V O
    rw [map_add,← sub_sub]
    exact sub_mem ha' hu
  · change c - pull f (w+u) ∈ V A
    rw [map_add,← sub_sub]
    exact e
lemma ConeExact.inj_mul (h: ConeExact O A f e z)
    (sur: ∀ x: H A,pureH (p+1) x → ∃ y,pureH (p+1) y ∧ act h.arr y = x)
    {x: H O} (hx: pureH p x) (he: cls O e * x = 0): x = 0:=by
  obtain ⟨b,hb,rfl⟩:=hx
  rw [cls_mul (r:=p+2) (by omega) h.cy hb,cls_zero_iff (cu_cy (by omega) h.cy hb)] at he
  obtain ⟨a,ha⟩:=Ex_open.mp he
  let c:=cu (p+1) z (pull f b) - pull f a
  have hc: δ c ∈ V A:=by
    unfold c
    rw [map_sub,δ_cu (by omega),pow_one,neg_smul,one_smul,δ_pull,δ_pull]
    have k:=h.arr.van ha
    rw [map_sub,pull_cu] at k
    have l:=V_cul (n:=p+2) h.prim (pull f b)
    rw [map_sub,LinearMap.sub_apply] at l
    convert sub_mem (add_mem l k) (V_cur (n:=p+2) z (h.arr.van hb)) using 1
    abel
  obtain ⟨_,⟨w,hw,rfl⟩,ew⟩:=sur _ ⟨c,hc,rfl⟩
  rw [act_cls _ hw,eq_comm,← sub_eq_zero,← map_sub] at ew
  obtain ⟨r,hr⟩:=Ex_open.mp ((cls_zero_iff (by
    rw [map_sub]; exact sub_mem hc (h.arr.cyc hw))).mp ew)
  have t: d3 f e z p (b,-a-w,r) ∈ germ3 O A (p+1):=by
    refine ⟨neg_mem hb,?_,?_⟩
    · change δ (-a-w) + cu (p+2) e b ∈ V O
      rw [map_sub,map_neg]
      convert sub_mem ha hw using 1
      abel
    · change pull f (-a-w) + cu (p+1) z (pull f b) - δ r ∈ V A
      rw [map_sub,map_neg]
      unfold c at hr
      convert hr using 1
      abel
  apply cls_zero
  cases p with
  | zero =>
    obtain ⟨s,hs⟩:=h.start _ t
    change b ∈ V O
    simpa [d0] using hs.1
  | succ p =>
    obtain ⟨s,hs⟩:=h.step _ t
    exact Ex_open.mpr ⟨-s.1,by rw [map_neg]; exact hs.1⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O: Set X} {A: Set Y} {p q r: ℕ}
variable {e: Cochain X 2} {z: Cochain Y 1} {f: Y → X}
def Flow (f: Y → X) (e: Cochain X 2) (z: Cochain Y 1) (p: ℕ)
    (x: H O) (y: H A):=
  ∃ (b: Cochain X p) (a: Cochain X (p+1)),δ b ∈ V O ∧ δ a + cu (p+2) e b ∈ V O ∧
    cls O b = x ∧ cls A (pull f a + cu (p+1) z (pull f b)) = y
variable {x x': H O} {y y': H A}
lemma Dta.closed (d: Dta O A f e z) {b: Cochain X p} {a: Cochain X (p+1)}
    (hb: δ b ∈ V O) (ha: δ a + cu (p+2) e b ∈ V O):
    δ (pull f a + cu (p+1) z (pull f b)) ∈ V A:=by
  rw [map_add,δ_pull,δ_cu (by omega),pow_one,neg_smul,one_smul,δ_pull]
  have k:=d.arr.van ha
  rw [map_add,pull_cu] at k
  have l:=V_cul (n:=p+2) d.prim (pull f b)
  rw [map_sub,LinearMap.sub_apply] at l
  convert sub_mem (add_mem k l) (V_cur (n:=p+2) z (d.arr.van hb)) using 1
  abel
lemma Flow.pure (h: Flow f e z p x y) (d: Dta O A f e z):
    pureH p x ∧ pureH (p+1) y:=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  exact ⟨⟨b,hb,rfl⟩,⟨_,d.closed hb ha,rfl⟩⟩
lemma Flow.zero (h: Flow f e z p x y) (d: Dta O A f e z): cls O e * x = 0:=by
  obtain ⟨b,a,hb,ha,rfl,_⟩:=h
  rw [cls_mul (r:=p+2) (by omega) d.cy hb]
  exact cls_zero (Ex_open.mpr ⟨-a,by rwa [map_neg,sub_neg_eq_add,add_comm _ (δ a)]⟩)
lemma Flow.exists_of_zero (d: Dta O A f e z) (hx: pureH p x) (he: cls O e * x = 0):
    ∃ y: H A,Flow f e z p x y:=by
  obtain ⟨b,hb,rfl⟩:=hx
  rw [cls_mul (r:=p+2) (by omega) d.cy hb,cls_zero_iff (cu_cy (by omega) d.cy hb)] at he
  obtain ⟨a,ha⟩:=Ex_open.mp he
  exact ⟨_,b,-a,hb,by rwa [map_neg,add_comm (-δ a),← sub_eq_add_neg],rfl,rfl⟩
lemma Flow.base (d: Dta O A f e z) (hx: pureH (p+1) x):
    Flow f e z p (0: H O) (act d.arr x):=by
  obtain ⟨a,ha,rfl⟩:=hx
  exact ⟨0,a,by simp,by simpa using ha,map_zero _,by simp [act_cls d.arr ha]⟩
lemma Flow.add (h: Flow f e z p x y) (k: Flow f e z p x' y'):
    Flow f e z p (x+x') (y+y'):=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  obtain ⟨u,v,hu,hv,rfl,rfl⟩:=k
  refine ⟨b+u,a+v,by rw [map_add]; exact add_mem hb hu,?_,map_add _ _ _,?_⟩
  · rw [map_add,map_add,add_add_add_comm]
    exact add_mem ha hv
  simp only [map_add]
  abel
lemma Flow.neg (h: Flow f e z p x y): Flow f e z p (-x) (-y):=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  exact ⟨-b,-a,by rw [map_neg]; exact neg_mem hb,
    by rw [map_neg,map_neg,← neg_add]; exact neg_mem ha,map_neg _ _,
    by rw [map_neg,map_neg,map_neg,← neg_add,map_neg]⟩
lemma Flow.unique0 (h: Flow f e z p x (0: H A)) (d: ConeExact O A f e z):
    x = 0:=by
  obtain ⟨b,a,hb,ha,rfl,he⟩:=h
  obtain ⟨c,hc⟩:=Ex_open.mp ((cls_zero_iff (d.closed hb ha)).mp he)
  have t: d3 f e z p (b,a,c) ∈ germ3 O A (p+1):=⟨neg_mem hb,ha,hc⟩
  apply cls_zero
  cases p with
  | zero =>
    obtain ⟨s,hs⟩:=d.start _ t
    change b ∈ V O
    simpa [d0] using hs.1
  | succ p =>
    obtain ⟨s,hs⟩:=d.step _ t
    exact Ex_open.mpr ⟨-s.1,by rw [map_neg]; exact hs.1⟩
lemma Flow.unique (h: Flow f e z p x y) (k: Flow f e z p x' y)
    (d: ConeExact O A f e z): x = x':=
  sub_eq_zero.mp (Flow.unique0 (p:=p) (by
    simpa only [sub_eq_add_neg,add_neg_cancel] using h.add k.neg) d)
lemma Flow.sur (d: ConeExact O A f e z) (hy: pureH (p+1) y):
    ∃ x: H O,Flow f e z p x y:=by
  obtain ⟨c,hc,rfl⟩:=hy
  obtain ⟨⟨b,a,w⟩,ht⟩:=d.step (p:=p) (0,0,c) ⟨by simp [d3],by simp [d3],
    by simpa [d3] using hc⟩
  refine ⟨_,b,a,by simpa [d3] using ht.1,by
    have k: 0 - (δ a + cu (p+2) e b) ∈ V O:=ht.2.1
    rwa [zero_sub,neg_mem_iff] at k,rfl,?_⟩
  symm
  apply cls_eq
  apply Ex_open.mpr
  exact ⟨-w,by rw [map_neg,sub_sub]; exact ht.2.2⟩
lemma Flow.mul (h: Flow f e z p x y) (d: Dta O A f e z)
    (hu: pureH q x') (hr: r = p+q):
    Flow f e z r (x*x') (y*act d.arr x'):=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  obtain ⟨u,hu,rfl⟩:=hu
  refine ⟨cu r b u,cu (r+1) a u,cu_cy hr hb hu,?_,(cls_mul hr hb hu).symm,?_⟩
  · have l:=V_cul (n:=r+2) ha u
    rw [map_add,LinearMap.add_apply,cu_assoc e b u (by omega) hr (by omega)] at l
    rw [δ_cu (by omega),add_right_comm (cu (r+2) (δ a) u)]
    exact add_mem l (Submodule.smul_mem _ _ (V_cur _ hu))
  rw [act_cls _ hu,cls_mul (r:=r+1) (by omega) (d.closed hb ha) (d.arr.cyc hu)]
  rw [pull_cu,pull_cu,map_add (cu (r+1)),LinearMap.add_apply,
    cu_assoc z (pull f b) (pull f u) (by omega) hr (by omega)]
variable {S T: Type} [TopologicalSpace S] [TopologicalSpace T] {U: Set S} {B: Set T}
variable {l: S → X} {j: T → Y} {g: T → S}
lemma Flow.nat (h: Flow f e z p x y) (d: Dta O A f e z)
    (hl: Arrow U O l) (hj: Arrow B A j) (hg: l ∘ g = f ∘ j):
    Flow g (pull l e) (pull j z) p (act hl x) (act hj y):=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  refine ⟨pull l b,pull l a,hl.cyc hb,?_,(act_cls hl hb).symm,?_⟩
  · rw [δ_pull,← pull_cu,← map_add]
    exact hl.van ha
  rw [act_cls hj (d.closed hb ha),map_add (pull j),pull_cu]
  have hh {n} (u: Cochain X n): pull g (pull l u) = pull j (pull f u):=
    congrArg (fun k: T → X ↦ pull k u) hg
  rw [hh,hh]
lemma Dta.act_zero (d: Dta O A f e z): act d.arr (cls O e) = 0:=by
  rw [act_cls _ d.cy]
  exact cls_zero (Ex_open.mpr ⟨z,by simpa using neg_mem d.prim⟩)
variable {N: Set S} {π: X → S} {u: H A}
structure ProjD (r: ℕ) (hπ: Arrow O N π) (d: ConeExact O A f e z)
    (u: H A): Prop where
  top: Flow f e z (2*r) (cls O e ^ r) u
  pair: PairH (2*r+1) (hπ.comp d.arr) u
namespace ProjD
variable {hπ: Arrow O N π} {d: ConeExact O A f e z}
variable (D: ProjD r hπ d u)
include D
lemma trace_val (h: Flow f e z p x y):
    ∃ v,Grade (2*r) p v ∧ cls O e ^ r * act hπ v = x:=by
  obtain ⟨w,v,hw,hv,g⟩:=D.pair.span (h.pure d.toDta).2
  rw [← g] at h
  refine ⟨v,?_,?_⟩
  · rcases hv with ⟨q,eq,hq⟩|hv
    · exact .inl ⟨q,by omega,hq⟩
    exact .inr hv
  have h₁:=Flow.base d.toDta (hw.act hπ)
  rw [act_comp] at h₁
  rcases hv with ⟨q,eq,hq⟩|rfl
  · have h₂:=D.top.mul d.toDta (hq.act hπ) (r:=p) (by omega)
    rw [act_comp] at h₂
    have hh:=h₁.add h₂
    rw [zero_add] at hh
    exact hh.unique h d
  rw [map_zero,mul_zero,add_zero] at h
  rw [map_zero,mul_zero]
  exact h₁.unique h d
lemma kill_top (hx: pureH p x) (he: cls O e * x = 0):
    ∃ v,Grade (2*r) p v ∧ cls O e ^ r * act hπ v = x:=by
  obtain ⟨y,hy⟩:=Flow.exists_of_zero d.toDta hx he
  exact D.trace_val hy
lemma van_pow {i: ℕ} (hi: i ≤ r) (hx: pureH p x) (he: cls O e ^ i * x = 0):
    act d.arr x = 0:=by
  induction i generalizing x with
  | zero => simp at he; rw [he,map_zero]
  | succ i ih =>
    have hc: pureH 2 (cls O e):=⟨e,d.cy,rfl⟩
    rw [pow_succ',mul_assoc] at he
    obtain ⟨v,hv,g⟩:=D.kill_top ((hc.pow i).mul hx rfl) he
    have ht: pureH p (cls O e ^ (r-i) * act hπ v):=by
      rcases hv with ⟨q,eq,hq⟩|rfl
      · exact (hc.pow _).mul (hq.act hπ) (by omega)
      rw [map_zero,mul_zero]
      exact pure_zero _ _
    have h:=ih (by omega) (hx.sub ht) (by
      rw [mul_sub,← mul_assoc,← pow_add,show i+(r-i)=r by omega,g,sub_self])
    rwa [map_sub,map_mul,map_pow,d.act_zero,zero_pow (by omega: r-i ≠ 0),
      zero_mul,sub_zero] at h
lemma ind_top {v: H N} (hv: pureH p v) (he: cls O e ^ r * act hπ v = 0): v = 0:=
  D.pair.inj hv (by rw [← act_comp hπ d.arr]; exact D.van_pow le_rfl (hv.act hπ) he)
end ProjD
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y S: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
variable {O: Set X} {A: Set Y} {N: Set S} {p q r: ℕ}
variable {e: Cochain X 2} {z: Cochain Y 1} {f: Y → X}
variable {π: X → S} {u: H A} {x: H O}
def pwt (r: ℕ): Fin (r+1) → ℕ:=fun i ↦ 2*i.val
def PB (d r: ℕ) (hπ: Arrow O N π) (a: H O):=
  HB d (pwt r) hπ (fun i ↦ a^i.val)
lemma ConeExact.ker0 (h: ConeExact O A f e z) (hx: pureH 0 x)
    (he: act h.arr x = 0): x = 0:=by
  obtain ⟨a,ha,rfl⟩:=hx
  rw [act_cls _ ha,cls_zero_iff (h.arr.cyc ha)] at he
  exact cls_zero (h.init a ⟨by simp [d0],ha,he⟩)
namespace ProjD
variable {hπ: Arrow O N π} {d: ConeExact O A f e z}
variable (D: ProjD r hπ d u)
include D
lemma reduce (hx: pureH p x): ∃ v,pureH p v ∧ act d.arr (x - act hπ v) = 0:=by
  obtain ⟨v,b,hv,hb,g⟩:=D.pair.span (hx.act d.arr)
  refine ⟨v,hv,?_⟩
  rw [map_sub,act_comp,← g,add_sub_cancel_left]
  suffices b = 0 by rw [this,map_zero,mul_zero]
  rcases hb with ⟨q,eq,hq⟩|h
  · subst p
    have h₁:=Flow.base d.toDta (hv.act hπ)
    rw [act_comp] at h₁
    have h₂:=D.top.mul d.toDta (hq.act hπ) (r:=q+2*r) (by omega)
    rw [act_comp] at h₂
    have ht:=h₁.add h₂
    rw [zero_add,g] at ht
    exact D.ind_top hq (ht.unique (Flow.base d.toDta hx) d)
  exact h
lemma last_zero: cls O e ^ (r+1) = 0:=by
  rw [pow_succ']
  exact D.top.zero d.toDta
lemma base_span {v: H N} (hv: pureH p v):
    ∃ a: Fin (r+1) → H N,(∀ i,Grade (pwt r i) p (a i)) ∧
      exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) a = act hπ v:=by
  refine ⟨fun i ↦ if i = 0 then v else 0,fun i ↦ ?_,?_⟩
  · dsimp only
    split
    · subst i
      exact .inl ⟨p,by simp [pwt],hv⟩
    exact .inr rfl
  simp [exH,Fin.sum_univ_succ]
lemma shift {v: H N} (hv: pureH (p+2) v) {a: Fin (r+1) → H N}
    (ha: ∀ i,Grade (pwt r i) p (a i)):
    ∃ b: Fin (r+1) → H N,(∀ i,Grade (pwt r i) (p+2) (b i)) ∧
      exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) b = act hπ v +
        exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) a * cls O e:=by
  let b: Fin (r+1) → H N:=Fin.cons v fun i ↦ a i.castSucc
  refine ⟨b,fun i ↦ ?_,?_⟩
  · induction i using Fin.cases with
    | zero => exact .inl ⟨p+2,rfl,hv⟩
    | succ i =>
      simp only [b,Fin.cons_succ]
      rcases ha i.castSucc with ⟨q,h,hq⟩|h
      · refine .inl ⟨q,?_,hq⟩
        simp only [pwt,Fin.val_castSucc,Fin.val_succ] at *
        omega
      exact .inr h
  unfold exH
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (n:=r),add_mul,Finset.sum_mul]
  simp only [b,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,
    Fin.val_castSucc,Fin.val_last,mul_assoc,← pow_succ,D.last_zero,mul_zero,add_zero]
variable [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
lemma span (hx: pureH p x): ∃ a: Fin (r+1) → H N,
    (∀ i,Grade (pwt r i) p (a i)) ∧
    exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) a = x:=by
  induction p using Nat.twoStepInduction generalizing x with
  | zero =>
    obtain ⟨v,hv,g⟩:=D.reduce hx
    rw [sub_eq_zero.mp (d.ker0 (hx.sub (hv.act hπ)) g)]
    exact D.base_span hv
  | one =>
    obtain ⟨v,hv,g⟩:=D.reduce hx
    rw [sub_eq_zero.mp (d.ker1 (hx.sub (hv.act hπ)) g)]
    exact D.base_span hv
  | more p ih _ =>
    obtain ⟨v,hv,g⟩:=D.reduce hx
    obtain ⟨y,hy,k⟩:=d.ker (hx.sub (hv.act hπ)) g
    obtain ⟨a,ha,rfl⟩:=ih hy
    have hc: pureH 2 (cls O e):=⟨e,d.cy,rfl⟩
    rw [(positive_comm hc even_two (by decide) _).eq] at k
    rw [(sub_eq_iff_eq_add'.mp k)]
    exact D.shift hv ha
lemma independent {a: Fin (r+1) → H N} (ha: ∀ i,Grade (pwt r i) p (a i))
    (he: exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) a = 0) (i: Fin (r+1)):
    a i = 0:=by
  have hc: pureH 2 (cls O e):=⟨e,d.cy,rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h:=congrArg (fun y ↦ y * cls O e ^ (r-i.val)) he
    simp only [exH,Finset.sum_mul,zero_mul,mul_assoc,← pow_add] at h
    rw [Finset.sum_eq_single i] at h
    · rw [show i.val + (r-i.val) = r by omega,
        ← ((positive_comm hc even_two (by decide) _).pow_left _).eq] at h
      rcases ha i with ⟨q,_,hq⟩|h0
      · exact D.ind_top hq h
      exact h0
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt|hgt
      · rw [ih j hlt,map_zero,zero_mul]
      rw [show j.val + (r-i.val) = r+1+(j.val-i.val-1) by omega,
        pow_add,D.last_zero,zero_mul,mul_zero]
    · simp
lemma basis (n: ℕ): PB n r hπ (cls O e):=by
  intro p _ x hx
  obtain ⟨a,ha,g⟩:=D.span hx
  refine ⟨a,⟨ha,g⟩,?_⟩
  rintro b ⟨hb,k⟩
  funext i
  exact sub_eq_zero.mp (D.independent (fun j ↦ (hb j).sub (ha j))
    (by rw [exH_sub,k,g,sub_self]) i)
end ProjD
lemma ConeExact.top_flow [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
    (d: ConeExact O A f e z) (hn: O.Nonempty)
    (hu: SphereH (2*r+1) d.arr.src u) (he: cls O e ^ (r+1) = 0):
    ∃ v,Flow f e z (2*r) (cls O e ^ r) v ∧ SphereH (2*r+1) d.arr.src v:=by
  have hc: pureH 2 (cls O e):=⟨e,d.cy,rfl⟩
  have h: ∀ i ≤ r,cls O e ^ i ≠ 0:=by
    intro i hi
    induction i with
    | zero => rw [pow_zero]; exact H_ne hn.choose_spec
    | succ i ih =>
      rw [pow_succ']
      intro hz
      apply ih (by omega)
      apply d.inj_mul _ (hc.pow i) hz
      intro y hy
      exact ⟨0,pure_zero _ _,by rw [(hu.span hy).1 (by omega),map_zero]⟩
  rw [pow_succ'] at he
  obtain ⟨v,hv⟩:=Flow.exists_of_zero d.toDta (hc.pow r) he
  refine ⟨v,hv,hu.other (hv.pure d.toDta).2 ?_⟩
  rintro rfl
  exact h r le_rfl (hv.unique0 d)
lemma HB.change {ι: Type} [Fintype ι] {w: ι → ℕ} {b: ι → H O}
    {π': Y → S} (hπ: Arrow O N π) (hπ': Arrow A N π')
    (hf: Arrow A O f) (hb: Bijective (act hf)) (hc: EqOn (π ∘ f) π' A)
    (h: HB p w hπ b): HB p w hπ' (fun i ↦ act hf (b i)):=by
  have g (a: ι → H N): exH hπ' (fun i ↦ act hf (b i)) a = act hf (exH hπ b a):=by
    simp only [exH,map_sum,map_mul,act_comp,act_congr (hπ.comp hf) hπ' hc]
  intro q hq y hy
  obtain ⟨x,hx,rfl⟩:=hy.pre hf hb.2
  obtain ⟨a,⟨ha,k⟩,uniq⟩:=h hq hx
  refine ⟨a,⟨ha,by rw [g,k]⟩,?_⟩
  rintro b ⟨h₁,h₂⟩
  rw [g] at h₂
  exact uniq b ⟨h₁,hb.1 h₂⟩
lemma PB.change {π': Y → S} (hπ: Arrow O N π) (hπ': Arrow A N π')
    (hf: Arrow A O f) (hb: Bijective (act hf)) (hc: EqOn (π ∘ f) π' A)
    (h: PB p r hπ x): PB p r hπ' (act hf x):=by
  simpa only [PB,map_pow] using HB.change hπ hπ' hf hb hc h
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open InnerProductSpace Module
variable {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {X: Type} [TopologicalSpace X] {x: X}
def rat (v w: V):=inner ℂ v w / inner ℂ v v
lemma rat_self {v: V} (h: v ≠ 0): rat v v = 1:=div_self (inner_self_ne_zero.mpr h)
lemma rat_smul {a b: ℂ} (ha: a ≠ 0) (v w: V):
    rat (a • v) (b • w) = rat v w * b / a:=by
  simp only [rat,inner_smul_left,inner_smul_right]
  have hn:=(map_ne_zero (starRingEnd ℂ)).mpr ha
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
lemma rat_cont {v w: X → V} (hv: ContinuousAt v x) (hw: ContinuousAt w x)
    (hn: v x ≠ 0): ContinuousAt (fun x ↦ rat (v x) (w x)) x:=
  (hv.inner hw).div (hv.inner hv) (inner_self_ne_zero.mpr hn)
lemma gauge_frame {v w: X → V} {a: X → ℂ} (hn: v x ≠ 0) (hc: ContinuousAt w x)
    (he: ∀ᶠ y in 𝓝 x,v y = a y • w y ∧ a y ≠ 0):
    Gauge x (fun z ↦ rat (v z.1) (v z.2)) a:=by
  have hw: w x ≠ 0:=fun h ↦ hn (by rw [he.self_of_nhds.1,h,smul_zero])
  refine ⟨he.mono fun _ h ↦ h.2,?_⟩
  have k:=rat_cont (hc.comp (continuous_fst.continuousAt (x:=(x,x))))
    (hc.comp continuous_snd.continuousAt) hw
  have h:=k.tendsto
  simp only [comp_apply,rat_self hw] at h
  apply h.congr'
  filter_upwards [continuous_fst.continuousAt.eventually he,
    continuous_snd.continuousAt.eventually he] with y h1 h2
  simp only [h1.1,h2.1,rat_smul h1.2]
  field_simp [h1.2,h2.2]
def rproj (v: V): V →L[ℂ] V:=
  (inner ℂ v v)⁻¹ • (innerSL ℂ v).smulRight v
lemma rproj_apply (v w: V): rproj v w = rat v w • v:=by
  simp [rproj,rat,smul_smul,div_eq_mul_inv,mul_comm]
lemma rproj_cont {v: V} (hv: v ≠ 0): ContinuousAt rproj v:=
  ((continuousAt_id.inner (𝕜:=ℂ) continuousAt_id).inv₀ (inner_self_ne_zero.mpr hv)).smul
    ((((ContinuousLinearMap.smulRightL ℂ V V).continuous.comp
      (innerSL ℂ (E:=V)).continuous).continuousAt).clm_apply continuousAt_id)
lemma rproj_smul {a: ℂ} (ha: a ≠ 0) (v: V): rproj (a • v) = rproj v:=by
  ext w
  rw [rproj_apply,rproj_apply,show rat (a • v) w = rat v w * 1 / a by
    simpa using rat_smul (b:=1) ha v w,smul_smul,div_mul_cancel₀ _ ha,mul_one]
def CPt (V: Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]:=
  {p: V →L[ℂ] V // ∃ v,v ≠ 0 ∧ rproj v = p}
  deriving TopologicalSpace
instance: MetricSpace (CPt V):=inferInstanceAs (MetricSpace {p: V →L[ℂ] V // ∃ v,v ≠ 0 ∧ rproj v = p})
def rep (p: CPt V):=p.property.choose
lemma rep_ne (p: CPt V): rep p ≠ 0:=p.property.choose_spec.1
lemma rep_eq (p: CPt V): rproj (rep p) = p.val:=p.property.choose_spec.2
lemma rep_apply (p: CPt V) (v: V): p.val v = rat (rep p) v • rep p:=by
  rw [← rep_eq p,rproj_apply]
lemma rep_fix (p: CPt V): p.val (rep p) = rep p:=by
  rw [rep_apply,rat_self (rep_ne _),one_smul]
def angleR (p: CPt V × CPt V):=rat (rep p.1) (rep p.2)
def region (f: V →L[ℂ] ℂ):={p: CPt V | f (rep p) ≠ 0}
def unitR (f: V →L[ℂ] ℂ) (p: CPt V):=(f (rep p))⁻¹ • rep p
lemma unitR_cont {f: V →L[ℂ] ℂ} {p: CPt V} (hp: p ∈ region f):
    ContinuousAt (unitR f) p ∧ region f ∈ 𝓝 p:=by
  let u:=fun q: CPt V ↦ q.val (rep p)
  have h: Continuous u:=continuous_subtype_val.clm_apply continuous_const
  have e: f (u p) ≠ 0:=by unfold u; rw [rep_fix]; exact hp
  have hf:=f.continuous.comp h
  have he:=hf.continuousAt.eventually_ne e
  have hn: ∀ᶠ q in 𝓝 p,rat (rep q) (rep p) ≠ 0 ∧ f (rep q) ≠ 0:=by
    filter_upwards [he] with q hq
    simp only [comp_apply,u,rep_apply,map_smul,smul_eq_mul,mul_ne_zero_iff] at hq
    exact hq
  refine ⟨((hf.continuousAt.inv₀ e).smul h.continuousAt).congr ?_,hn.mono fun _ h ↦ h.2⟩
  filter_upwards [hn] with q hq
  simp [u,unitR,rep_apply,smul_smul,mul_assoc,hq.1]
lemma region_open (f: V →L[ℂ] ℂ): IsOpen (region f):=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ (unitR_cont h).2
lemma unitR_gauge {f: V →L[ℂ] ℂ} {p: CPt V} (hp: p ∈ region f):
    Gauge p angleR (f ∘ rep):=by
  refine gauge_frame (rep_ne _) (unitR_cont hp).1 ?_
  filter_upwards [(region_open f).eventually_mem hp] with q hq
  exact ⟨(smul_inv_smul₀ (show f (rep q) ≠ 0 from hq) _).symm,hq⟩
lemma angleR_flat: Flat univ (angleR (V:=V)):=
  fun p _ ↦ (unitR_gauge (p:=p) (f:=innerSL ℂ (rep p))
    (inner_self_ne_zero.mpr (rep_ne _))).twist
variable [Nontrivial V]
def ray (v: V): CPt V:=by
  classical
  exact if h: v ≠ 0 then ⟨rproj v,v,h,rfl⟩ else
    ⟨rproj (exists_ne (0: V)).choose,_,(exists_ne (0: V)).choose_spec,rfl⟩
lemma ray_val {v: V} (hv: v ≠ 0): (ray v).val = rproj v:=by simp [ray,hv]
lemma ray_cont {v: V} (hv: v ≠ 0): ContinuousAt ray v:=by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  apply (rproj_cont hv).congr
  filter_upwards [continuousAt_id.eventually_ne hv] with w hw using (ray_val hw).symm
lemma ray_rep (p: CPt V): ray (rep p) = p:=
  Subtype.ext ((ray_val (rep_ne _)).trans (rep_eq _))
lemma ray_smul {a: ℂ} (ha: a ≠ 0) {v: V} (hv: v ≠ 0): ray (a • v) = ray v:=by
  apply Subtype.ext
  rw [ray_val (smul_ne_zero ha hv),ray_val hv,rproj_smul ha]
def scalarR (v: V):=rat (rep (ray v)) v
lemma scalarR_eq {v: V} (hv: v ≠ 0): scalarR v • rep (ray v) = v:=by
  rw [scalarR,← rep_apply,ray_val hv,rproj_apply,rat_self hv,one_smul]
lemma scalarR_ne {v: V} (hv: v ≠ 0): scalarR v ≠ 0:=by
  intro h
  have e:=scalarR_eq hv
  rw [h,zero_smul] at e
  exact hv e.symm
lemma scalarR_gauge {v: V} (hv: v ≠ 0):
    Gauge v (angleR ∘ Prod.map ray ray) (fun w ↦ (scalarR w)⁻¹):=by
  refine gauge_frame (v:=rep ∘ ray) (rep_ne _) continuousAt_id ?_
  filter_upwards [continuousAt_id.eventually_ne hv] with w hw
  exact ⟨((inv_smul_eq_iff₀ (scalarR_ne hw)).mpr (scalarR_eq hw).symm).symm,inv_ne_zero (scalarR_ne hw)⟩
instance [FiniteDimensional ℂ V]: CompactSpace (CPt V):=by
  have: FiniteDimensional ℝ V:=FiniteDimensional.trans ℝ ℂ V
  have h: ContinuousOn ray (Metric.sphere (0: V) 1):=by
    intro v hv
    exact (ray_cont (norm_ne_zero_iff.mp (by simpa [Metric.mem_sphere] using
      (show dist v 0 ≠ 0 from (Metric.mem_sphere.mp hv) ▸ one_ne_zero)))).continuousWithinAt
  constructor
  convert (isCompact_sphere (0: V) 1).image_of_continuousOn h
  symm
  apply eq_univ_of_forall
  intro p
  have hn:=(rep_ne p)
  refine ⟨(‖rep p‖: ℂ)⁻¹ • rep p,?_,?_⟩
  · simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℂ) hn
  · rw [ray_smul (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hn)) hn,ray_rep]
lemma ray_arrow: Arrow (punct V) univ ray:=
  ⟨punct_open _,fun _ h ↦ (ray_cont h).continuousWithinAt,fun _ _ ↦ trivial⟩
lemma region_ray (f: V →L[ℂ] ℂ) {v: V} (hv: v ≠ 0):
    ray v ∈ region f ↔ f v ≠ 0:=by
  have e: scalarR v * f (rep (ray v)) = f v:=by
    rw [← smul_eq_mul,← map_smul,scalarR_eq hv]
  rw [← e,mul_ne_zero_iff,and_iff_right (scalarR_ne hv)]
  rfl
lemma unitR_ray {f: V →L[ℂ] ℂ} {v: V} (hv: v ≠ 0) (hf: f v ≠ 0):
    f v • unitR f (ray v) = v:=by
  have he: f (rep (ray v)) ≠ 0:=(region_ray _ hv).mpr hf
  have e: scalarR v * f (rep (ray v)) = f v:=by
    rw [← smul_eq_mul,← map_smul,scalarR_eq hv]
  rw [unitR,smul_smul,← e,mul_inv_cancel_right₀ he,scalarR_eq hv]
lemma unitR_id {f: V →L[ℂ] ℂ} {p: CPt V} (h: p ∈ region f):
    f (unitR f p) = 1 ∧ ray (unitR f p) = p:=by
  change f (rep p) ≠ 0 at h
  rw [unitR,ray_smul (inv_ne_zero h) (rep_ne _),ray_rep,map_smul,smul_eq_mul,inv_mul_cancel₀ h]
  exact ⟨rfl,rfl⟩
lemma unitR_ne {f: V →L[ℂ] ℂ} {p: CPt V} (h: p ∈ region f): unitR f p ≠ 0:=
  smul_ne_zero (inv_ne_zero (show f (rep p) ≠ 0 from h)) (rep_ne _)
lemma gauge_pull {a: X × X → ℂ} {v: X → ℂ} {Y: Type} [TopologicalSpace Y]
    {y: Y} {f: Y → X} (h: Gauge (f y) a v) (hf: ContinuousAt f y):
    Gauge y (a ∘ Prod.map f f) (v ∘ f):=
  ⟨hf.eventually h.1,h.2.comp ((hf.comp continuous_fst.continuousAt).prodMk_nhds
    (hf.comp continuous_snd.continuousAt))⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X: Type} [TopologicalSpace X] {O: Set X} {p r: ℕ}
lemma cover_prod [CompletelyNormalSpace X] {ι: Type} (s: List ι) (F: ι → Set X)
    (op: ∀ i,IsOpen (F i)) (x: ι → H O) (hx: ∀ i,pureH p (x i))
    (ho: IsOpen O) (hc: O ⊆ ⋃ i ∈ s,F i)
    (hz: ∀ i ∈ s,∀ U,∀ hu: IsOpen U,∀ h: U ⊆ O,U ⊆ F i → res hu h (x i) = 0):
    (s.map x).prod = 0:=by
  have hu: ∀ t: List ι,pureH (p*t.length) (t.map x).prod:=by
    intro t
    induction t with
    | nil => simpa using pure_one O
    | cons i t ih =>
      rw [List.map_cons,List.prod_cons]
      exact (hx i).mul ih (by simp [Nat.mul_succ,Nat.add_comm])
  induction s generalizing O with
  | nil =>
    obtain ⟨b,hb,e⟩:=hu []
    rw [← e]
    exact cls_zero (V_le_Ex _ _ _ fun z h ↦ by simpa using hc h)
  | cons i s ih =>
    let W:=O ∩ ⋃ j ∈ s,F j
    have hw: IsOpen W:=ho.inter (isOpen_biUnion fun j _ ↦ op j)
    have hn: W ⊆ O:=inter_subset_left
    rw [List.map_cons,List.prod_cons]
    apply cover_mul (hx i) (hu s) (ho.inter (op i)) hw inter_subset_left hn
    · intro z h
      obtain ⟨j,hj,hzz⟩:=mem_iUnion₂.mp (hc h)
      rcases List.mem_cons.mp hj with rfl|hj
      · exact .inl ⟨h,hzz⟩
      exact .inr ⟨h,mem_iUnion₂.mpr ⟨j,hj,hzz⟩⟩
    · exact hz i List.mem_cons_self _ _ _ inter_subset_right
    rw [map_list_prod,List.map_map]
    apply ih (res hw hn ∘ x) (fun j ↦ (hx j).act (incH hw hn)) hw inter_subset_right
    · intro j hj U hU hUO hUj
      rw [comp_apply,res_comp]
      exact hz j (List.mem_cons_of_mem i hj) U hU _ hUj
    intro t
    simpa only [map_list_prod,List.map_map] using! (hu t).act (incH hw hn)
lemma cover_pow [CompletelyNormalSpace X] (F: Fin r → Set X)
    (op: ∀ i,IsOpen (F i)) {x: H O} (hx: pureH p x)
    (ho: IsOpen O) (hc: O ⊆ ⋃ i,F i)
    (hz: ∀ i,∀ U,∀ hu: IsOpen U,∀ h: U ⊆ O,U ⊆ F i → res hu h x = 0):
    x^r = 0:=by
  have h:=cover_prod (List.finRange r) F op (fun _ ↦ x) (fun _ ↦ hx) ho
    (by simpa using hc) (fun i _ ↦ hz i)
  simpa [List.map_const'] using h
variable {B: Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [Nontrivial B]
def hopfR (x: X × B):=(x.1,ray x.2)
abbrev kernelR: (X × CPt B) × (X × CPt B) → ℂ:=angleR ∘ Prod.map Prod.snd Prod.snd
def betaR: Cochain (X × B) 1:=
  arcC (adjust (kernelR ∘ Prod.map hopfR hopfR) (fun y ↦ (scalarR y.2)⁻¹))
lemma hopfData (ho: IsOpen O): Dta (O ×ˢ univ) (O ×ˢ punct B) hopfR (curlC kernelR) betaR:=by
  refine ⟨ray_arrow.prod ho,(angleR_flat.act (secondH ho isOpen_univ)).cyc,?_⟩
  rw [← neg_sub]
  apply neg_mem
  intro x hx
  exact (gauge_pull (f:=Prod.snd) (y:=x) (scalarR_gauge hx.2) continuous_snd.continuousAt).van
variable {U: Set (X × CPt B)} {L: B →L[ℂ] ℂ}
def horizR (x: X × B):=(hopfR x,L x.2)
lemma ker_gauge {x: X × CPt B} (h: x.2 ∈ region L):
    Gauge x kernelR ((L ∘ rep) ∘ Prod.snd):=by
  unfold kernelR
  exact gauge_pull (f:=Prod.snd) (y:=x) (unitR_gauge h) continuous_snd.continuousAt
variable [TopologicalSpace.MetrizableSpace X]
lemma horizR_iso (ho: IsOpen O) (hu: IsOpen U) (h: U ⊆ O ×ˢ univ) (hl: U ⊆ O ×ˢ region L):
    ∃ hg: Arrow ((O ×ˢ punct B) ∩ hopfR ⁻¹' U) (U ×ˢ punct ℂ) (horizR (L:=L)),
      Bijective (act hg):=by
  let A:=(O ×ˢ punct B) ∩ hopfR ⁻¹' U
  have k:=(hopfData (B:=B) ho).arr.part hu
  have ne (x: X × B) (hx: x ∈ A): L x.2 ≠ 0:=(region_ray _ hx.1.2).mp (hl hx.2).2
  have hg: Arrow A (U ×ˢ punct ℂ) (horizR (L:=L)):=
    ⟨k.src,k.cont.prodMk (L.continuous.comp continuous_snd).continuousOn,
      fun x hx ↦ ⟨hx.2,ne x hx⟩⟩
  let g:=fun x: (X × CPt B) × ℂ ↦ (x.1.1,x.2 • unitR L x.1.2)
  have hi: ∀ x ∈ U ×ˢ punct ℂ,horizR (L:=L) (g x) = x:=by
    intro x hx
    have e:=(hl hx.1).2
    simp only [horizR,g,hopfR,ray_smul (show x.2 ≠ 0 from hx.2) (unitR_ne e),map_smul,
      (unitR_id e).1,(unitR_id e).2,smul_eq_mul,mul_one]
  refine ⟨hg,act_equiv hg (r:=g) ⟨hu.prod (punct_open _),?_,?_⟩ ?_ hi⟩
  · intro x hx
    have hc: ContinuousAt (fun y: (X × CPt B) × ℂ ↦ unitR L y.1.2) x:=
      (unitR_cont (hl hx.1).2).1.comp (f:=fun y: (X × CPt B) × ℂ ↦ y.1.2)
        continuous_fst.snd.continuousAt
    exact continuous_fst.fst.continuousWithinAt.prodMk
      (continuous_snd.continuousWithinAt.smul hc.continuousWithinAt)
  · intro x hx
    exact ⟨⟨(h hx.1).1,smul_ne_zero (show x.2 ≠ 0 from hx.2) (unitR_ne (hl hx.1).2)⟩,
      show hopfR (g x) ∈ U by rw [show hopfR (g x) = x.1 from congrArg Prod.fst (hi x hx)]; exact hx.1⟩
  · intro x hx
    exact Prod.ext rfl (unitR_ray hx.1.2 (ne x hx))
set_option maxHeartbeats 230000 in
lemma hopfLocal (ho: IsOpen O) (hu: IsOpen U)
    (h: U ⊆ O ×ˢ univ) (hl: U ⊆ O ×ˢ region L):
    ConeExact U ((O ×ˢ punct B) ∩ hopfR ⁻¹' U) hopfR (curlC kernelR) betaR:=by
  let A:=(O ×ˢ punct B) ∩ hopfR ⁻¹' U
  let v: X × B → ℂ:=fun x ↦ (scalarR x.2)⁻¹
  let w: X × CPt B → ℂ:=(L ∘ rep) ∘ Prod.snd
  let a: (X × B) × (X × B) → ℂ:=kernelR ∘ Prod.map hopfR hopfR
  have d:=(hopfData ho).part hu h
  have hw (x) (hx: x ∈ U): Gauge x kernelR w:=
    ker_gauge (hl hx).2
  refine TrivDta.exact (v:=arcC (adjust kernelR w)) ⟨d,?_,?_⟩
  · rw [← neg_sub]
    exact neg_mem (show curlC kernelR - δ (arcC (adjust kernelR w)) ∈ V U from
      fun x hx ↦ (hw x hx).van)
  have hv (x) (hx: x ∈ A): Gauge x a v:=
    gauge_pull (f:=Prod.snd) (y:=x) (scalarR_gauge hx.1.2) continuous_snd.continuousAt
  have hk (x) (hx: x ∈ A): Gauge x a (w ∘ hopfR):=
    gauge_pull (f:=hopfR) (y:=x) (hw _ hx.2) (d.arr.cont.continuousAt (d.arr.src.mem_nhds hx))
  obtain ⟨hg,hb⟩:=horizR_iso ho hu h hl
  have hh:=(secondH hu (punct_open ℂ)).comp hg
  have he: EqOn ((w ∘ hopfR) / v) (Prod.snd ∘ horizR (L:=L)) A:=by
    intro x hx
    change L (rep (ray x.2)) / (scalarR x.2)⁻¹ = L x.2
    rw [div_inv_eq_mul,mul_comm,← smul_eq_mul,← map_smul,scalarR_eq hx.1.2]
  have hn: Arrow A (punct ℂ) ((w ∘ hopfR) / v):=
    ⟨d.arr.src,hh.cont.congr he,fun x hx ↦ (he hx).symm ▸ hh.maps hx⟩
  change PairH 1 d.arr (cls A (arcC (adjust a v) - arcC (adjust a (w ∘ hopfR))))
  rw [gauge_sub hv hk hn,act_congr hn hh he,← act_comp]
  exact PairH.lift hg hb (winding_sphere.2 hu)
variable [FiniteDimensional ℂ B]
lemma coord_cover (hd: Module.finrank ℂ B = r):
    ∃ L: Fin r → B →L[ℂ] ℂ,∀ p: CPt B,∃ i,p ∈ region (L i):=by
  let b:=Module.finBasisOfFinrankEq ℂ B hd
  refine ⟨fun i ↦ (b.coord i).toContinuousLinearMap,?_⟩
  intro p
  by_contra! h
  apply rep_ne p
  apply b.ext_elem
  intro i
  rw [map_zero,Finsupp.zero_apply]
  exact not_ne_iff.mp (h i)
lemma hopf_exact (ho: IsOpen O):
    ConeExact (O ×ˢ univ) (O ×ˢ punct B) hopfR (curlC kernelR) betaR:=by
  obtain ⟨L,hL⟩:=coord_cover (B:=B) rfl
  apply ConeExact.cover (hopfData ho) (ho.prod isOpen_univ) Finset.univ
    (fun i ↦ O ×ˢ region (L i)) (fun i ↦ ho.prod (region_open _))
  · intro x hx
    obtain ⟨i,hi⟩:=hL x.2
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hx.1,hi⟩
  exact fun _ _ _ hu h hl ↦ hopfLocal ho hu h hl
set_option maxHeartbeats 230000 in
lemma hopf_power (ho: IsOpen O) (hd: Module.finrank ℂ B = r):
    curl (O ×ˢ (univ: Set (CPt B))) kernelR ^ r = 0:=by
  obtain ⟨L,hL⟩:=coord_cover hd
  have hk: Flat (O ×ˢ univ) (kernelR (X:=X) (B:=B)):=
    angleR_flat.act (secondH ho isOpen_univ)
  apply cover_pow (fun i ↦ O ×ˢ region (L i)) (fun i ↦ ho.prod (region_open _))
    hk.pure (ho.prod isOpen_univ)
  · intro x hx
    obtain ⟨i,hi⟩:=hL x.2
    exact mem_iUnion.mpr ⟨i,hx.1,hi⟩
  intro i U hu h hl
  rw [curl,res_cls hu h hk.cyc]
  exact curl_zero (a:=kernelR) (v:=(L i ∘ rep) ∘ Prod.snd) (fun _ hx ↦
    ker_gauge (hl hx).2)
lemma insert_unit {Z: Type} [TopologicalSpace Z] {W: Set Z} (hw: IsOpen W):
    Arrow W ((univ: Set Unit) ×ˢ W) (fun z ↦ ((),z)):=
  ⟨hw,continuousOn_const.prodMk continuousOn_id,fun _ h ↦ ⟨trivial,h⟩⟩
lemma ray_basis (ho: IsOpen O) (hd: Module.finrank ℂ B = r+1) (n: ℕ):
    PB n r (firstH ho isOpen_univ) (curl (O ×ˢ (univ: Set (CPt B))) kernelR):=by
  have: FiniteDimensional ℝ B:=FiniteDimensional.trans ℝ ℂ B
  obtain ⟨u,hu⟩:=sphere_dim (V:=B) (r:=2*r+1) (by
    rw [← Module.finrank_mul_finrank ℝ ℂ B,Complex.finrank_real_complex,hd]; omega)
  have d:=hopf_exact (B:=B) (isOpen_univ (X:=Unit))
  have h:=hu.equiv (ha:=d.arr.src) (secondH (isOpen_univ (X:=Unit)) (punct_open B))
    (insert_unit (punct_open B)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨z,hz,hs⟩:=d.top_flow ⟨((),ray (0: B)),trivial,trivial⟩ h
    (hopf_power isOpen_univ hd)
  have hv:=hs.equiv (ha:=punct_open B) (insert_unit (punct_open B))
    (secondH isOpen_univ (punct_open B)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let l:=(insert_unit (isOpen_univ (X:=CPt B))).comp (secondH ho isOpen_univ)
  let j:=(insert_unit (punct_open B)).comp (secondH ho (punct_open B))
  have ht:=hz.nat d.toDta l j (g:=hopfR) rfl
  rw [map_pow,act_cls l d.cy] at ht
  have hp:=hv.2 ho
  rw [act_comp] at hp
  have hc: ProjD r (firstH ho isOpen_univ) (hopf_exact ho) (act j z):=⟨ht,hp⟩
  exact hc.basis n
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open InnerProductSpace
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {v: X → V} {w: X → W} {x: X} {O U: Set X} {N: Set Y}
  {a b: X → ℂ}
def StepR (x: X) (v: X → V) (a: X → ℂ):=
  v x ≠ 0 ∧ (∀ᶠ y in 𝓝 x,a y ≠ 0) ∧ ContinuousAt (fun y ↦ (a y)⁻¹ • v y) x
def LineR (O: Set X) (v: X → V):=∀ x ∈ O,∃ a,StepR x v a
abbrev pairingR (v: X → V): X × X → ℂ:=fun p ↦ rat (v p.1) (v p.2)
def firstR (O: Set X) (v: X → V):=curl O (pairingR v)
lemma StepR.gauge (h: StepR x v a): Gauge x (pairingR v) a:=by
  refine gauge_frame h.1 h.2.2 ?_
  filter_upwards [h.2.1] with y hy using ⟨(smul_inv_smul₀ hy _).symm,hy⟩
lemma StepR.pull {f: Y → X} {y: Y} (h: StepR (f y) v a) (hf: ContinuousAt f y):
    StepR y (v ∘ f) (a ∘ f):=
  ⟨h.1,hf.eventually h.2.1,h.2.2.comp hf⟩
lemma StepR.map {T: X → V →L[ℂ] W} (h: StepR x v a) (ht: ContinuousAt T x)
    (hne: T x (v x) ≠ 0): StepR x (fun y ↦ T y (v y)) a:=by
  refine ⟨hne,h.2.1,?_⟩
  simpa only [map_smul] using ht.clm_apply h.2.2
lemma StepR.eventually (h: StepR x v a): ∀ᶠ y in 𝓝 x,v y ≠ 0:=by
  filter_upwards [h.2.2.eventually_ne (smul_ne_zero (inv_ne_zero h.2.1.self_of_nhds)
    h.1)] with y hy
  exact fun e ↦ hy (by rw [e,smul_zero])
lemma StepR.ratio (h: StepR x v a) (k: StepR x w a):
    Gauge x (pairingR v / pairingR w) (fun _ ↦ 1):=by
  have e:=(h.gauge.div k.gauge).2
  refine ⟨Eventually.of_forall (fun _ ↦ one_ne_zero),e.congr' ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually h.2.1,
    continuous_snd.continuousAt.eventually h.2.1] with p h1 h2
  simp only [Pi.div_apply,div_self h1,div_self h2]
lemma LineR.flat (h: LineR O v): Flat O (pairingR v):=by
  intro x hx
  obtain ⟨a,ha⟩:=h x hx
  exact ha.gauge.twist
lemma LineR.pure (h: LineR O v): pureH 2 (firstR O v):=h.flat.pure
lemma LineR.ne (h: LineR O v) (hx: x ∈ O): v x ≠ 0:=(h x hx).choose_spec.1
lemma LineR.sub (h: LineR O v) (hu: U ⊆ O): LineR U v:=
  fun _ hx ↦ h _ (hu hx)
lemma LineR.pull {f: Y → X} (h: LineR O v) (hf: Arrow N O f):
    LineR N (v ∘ f):=by
  intro y hy
  obtain ⟨a,ha⟩:=h _ (hf.maps hy)
  exact ⟨_,ha.pull (f:=f) (hf.cont.continuousAt (hf.src.mem_nhds hy))⟩
lemma firstR_pull {f: Y → X} (h: LineR O v) (hf: Arrow N O f):
    act hf (firstR O v) = firstR N (v ∘ f):=act_curl h.flat hf
lemma firstR_res (h: LineR O v) (hu: IsOpen U) (hi: U ⊆ O):
    res hu hi (firstR O v) = firstR U v:=res_cls hu hi h.flat.cyc
lemma firstR_eq (h: LineR O v) (k: ∀ x ∈ O,∀ a,StepR x v a → StepR x w a):
    firstR O v = firstR O w:=by
  have l: ∀ x ∈ O,∃ a,StepR x v a ∧ StepR x w a:=by
    intro x hx
    obtain ⟨a,ha⟩:=h x hx
    exact ⟨a,ha,k x hx a ha⟩
  apply curl_compare h.flat (LineR.flat (v:=w) fun x hx ↦ ⟨_,(l x hx).choose_spec.2⟩)
  intro x hx
  obtain ⟨a,ha,hb⟩:=l x hx
  exact ha.ratio hb
lemma LineR.map {T: X → V →L[ℂ] W} (h: LineR O v) (ho: IsOpen O)
    (ht: ContinuousOn T O) (hne: ∀ x ∈ O,T x (v x) ≠ 0):
    LineR O (fun y ↦ T y (v y)):=by
  intro x hx
  obtain ⟨a,ha⟩:=h x hx
  exact ⟨_,ha.map (ht.continuousAt (ho.mem_nhds hx)) (hne _ hx)⟩
lemma firstR_map {T: X → V →L[ℂ] W} (h: LineR O v) (ho: IsOpen O)
    (ht: ContinuousOn T O) (hne: ∀ x ∈ O,T x (v x) ≠ 0):
    firstR O v = firstR O (fun y ↦ T y (v y)):=
  firstR_eq h fun x hx _ ha ↦ ha.map (ht.continuousAt (ho.mem_nhds hx)) (hne _ hx)
lemma rep_line: LineR (univ: Set (CPt V)) rep:=by
  intro p _
  have hp: p ∈ region (innerSL ℂ (rep p)):=inner_self_ne_zero.mpr (rep_ne _)
  exact ⟨_,rep_ne _,(unitR_gauge hp).1,(unitR_cont hp).1⟩
variable [Nontrivial V]
lemma StepR.ray_cont (h: StepR x v a): ContinuousAt (ray ∘ v) x:=by
  have hn:=smul_ne_zero (inv_ne_zero h.2.1.self_of_nhds) h.1
  apply ((MO362233Gauss.ray_cont hn).comp (x:=x) (f:=fun y ↦ (a y)⁻¹ • v y) h.2.2).congr
  filter_upwards [h.2.1,h.eventually] with y hy ey using ray_smul (inv_ne_zero hy) ey
lemma LineR.ray (h: LineR O v) (ho: IsOpen O): Arrow O univ (ray ∘ v):=
  ⟨ho,fun x hx ↦ (h x hx).choose_spec.ray_cont.continuousWithinAt,mapsTo_univ _ _⟩
lemma firstR_ray (h: LineR O v) (ho: IsOpen O):
    firstR O v = firstR O (rep ∘ ray ∘ v):=by
  apply curl_compare h.flat (rep_line.pull (h.ray ho)).flat (v:=scalarR ∘ v)
  intro x hx
  obtain ⟨a,ha⟩:=h x hx
  have hc: StepR x (rep ∘ ray ∘ v) (fun y ↦ a y / scalarR (v y)):=by
    refine ⟨rep_ne _,?_,ha.2.2.congr ?_⟩
    · filter_upwards [ha.2.1,ha.eventually] with y hy ey using div_ne_zero hy (scalarR_ne ey)
    filter_upwards [ha.eventually] with y ey
    simp only [comp_apply,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm (scalarR _),← smul_smul,scalarR_eq ey]
  have he:=ha.gauge.div hc.gauge
  refine ⟨ha.eventually.mono fun _ hy ↦ scalarR_ne hy,he.2.congr' ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually ha.2.1,
    continuous_snd.continuousAt.eventually ha.2.1] with p h1 h2
  simp only [Pi.div_apply,div_div_cancel₀ h1,div_div_cancel₀ h2,comp_apply]
lemma rep_ray_fix {L: V →L[ℂ] V} {z: V} (hn: z ≠ 0) (he: L z = z):
    L (rep (ray z)) = rep (ray z):=by
  apply smul_right_injective _ (scalarR_ne hn)
  dsimp only
  rw [← map_smul,scalarR_eq hn,he]
lemma ray_map_ray [Nontrivial W] (T: V →L[ℂ] W) {z: V} (hn: z ≠ 0) (ht: T z ≠ 0):
    ray (T (rep (ray z))) = ray (T z):=by
  have e: scalarR z • T (rep (ray z)) = T z:=by rw [← map_smul,scalarR_eq hn]
  have h: T (rep (ray z)) ≠ 0:=fun hz ↦ ht (by rw [← e,hz,smul_zero])
  exact (ray_smul (scalarR_ne hn) h).symm.trans (congrArg ray e)
lemma LineR.nonzero [Nontrivial W] {T: X → V →L[ℂ] W} (h: LineR O v)
    (ho: IsOpen O) (ht: ContinuousOn T O) (hne: ∀ x ∈ O,T x (v x) ≠ 0):
    Arrow O univ (MO362233Gauss.ray ∘ fun x ↦ T x (v x)) ∧
    firstR O v = firstR O (rep ∘ MO362233Gauss.ray ∘ fun x ↦ T x (v x)):=
  ⟨(h.map ho ht hne).ray ho,(firstR_map h ho ht hne).trans (firstR_ray (h.map ho ht hne) ho)⟩
lemma LineR.comp {f: Y → X} (h: LineR univ v) (hf: Continuous f):
    LineR univ (v ∘ f):=h.pull (Arrow.all hf)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X: Type} [TopologicalSpace X] {O U: Set X} {r: ℕ}
variable {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
abbrev ProjR (P: X → V →L[ℂ] V):=
  {z: X × CPt V // P z.1 (rep z.2) = rep z.2}
def baseR (P: X → V →L[ℂ] V) (p: ProjR P):=p.val.1
def tautR (P: X → V →L[ℂ] V) (p: ProjR P):=rep p.val.2
def xiR (P: X → V →L[ℂ] V):=firstR univ (tautR P)
lemma baseR_cont (P: X → V →L[ℂ] V): Continuous (baseR P):=
  continuous_subtype_val.fst
variable [Nontrivial V]
lemma tautR_line (P: X → V →L[ℂ] V): LineR univ (tautR P):=
  rep_line.comp continuous_subtype_val.snd
lemma xiR_pure (P: X → V →L[ℂ] V): pureH 2 (xiR P):=(tautR_line P).pure
structure FrameR (P: X → V →L[ℂ] V) (O: Set X)
    (A: X → V →L[ℂ] W) (T: X → W →L[ℂ] V): Prop where
  opn: IsOpen O
  ca: ContinuousOn A O
  ct: ContinuousOn T O
  at_id: ∀ x ∈ O,∀ z,A x (T x z) = z
  ta: ∀ x ∈ O,∀ z,T x (A x z) = P x z
namespace FrameR
variable {P: X → V →L[ℂ] V} {A: X → V →L[ℂ] W} {T: X → W →L[ℂ] V}
variable (h: FrameR P O A T)
include h
lemma sub (hu: IsOpen U) (hi: U ⊆ O): FrameR P U A T:=
  ⟨hu,h.ca.mono hi,h.ct.mono hi,fun x hx ↦ h.at_id x (hi hx),fun x hx ↦ h.ta x (hi hx)⟩
lemma embed (x: X) (hx: x ∈ O) {v: W} (hv: v ≠ 0): T x v ≠ 0:=by
  intro e
  apply hv
  rw [← h.at_id x hx v,e,map_zero]
lemma fix (x: X) (hx: x ∈ O) (v: W): P x (T x v) = T x v:=by
  rw [← h.ta x hx,h.at_id x hx]
lemma read (p: ProjR P) (hp: baseR P p ∈ O):
    A (baseR P p) (tautR P p) ≠ 0:=by
  have e:=(h.ta _ hp (tautR P p)).trans p.property
  intro he
  exact rep_ne p.val.2 (e.symm.trans (by rw [he,map_zero]))
variable [Nontrivial W]
omit h in
def coord (P: X → V →L[ℂ] V) (A: X → V →L[ℂ] W) (p: ProjR P):=
  (baseR P p,ray (A (baseR P p) (tautR P p)))
lemma chart: Arrow (baseR P ⁻¹' O) (O ×ˢ univ) (coord P A):=by
  refine ⟨h.opn.preimage (baseR_cont P),?_,fun _ hx ↦ ⟨hx,trivial⟩⟩
  have hb:=Arrow.pre (baseR_cont P) h.opn
  exact hb.cont.prodMk (((tautR_line P).sub (subset_univ _)).map hb.src
    (h.ca.comp hb.cont hb.maps) h.read |>.ray hb.src).cont
lemma coord_arrow: act h.chart (curl _ kernelR) =
    res (h.opn.preimage (baseR_cont P)) (subset_univ _) (xiR P):=by
  have hb:=Arrow.pre (baseR_cont P) h.opn
  have hc:=((tautR_line P).sub (subset_univ _)).nonzero hb.src
    (h.ca.comp hb.cont hb.maps) h.read
  unfold xiR
  rw [firstR_res (tautR_line P),hc.2]
  exact firstR_pull (rep_line.pull (secondH h.opn isOpen_univ)) _
lemma back (ho: O.Nonempty): ∃ g,Arrow (O ×ˢ univ) (baseR P ⁻¹' O) g ∧
    EqOn (g ∘ coord P A) id (baseR P ⁻¹' O) ∧
    EqOn (coord P A ∘ g) id (O ×ˢ univ):=by
  classical
  let D:=O ×ˢ (univ: Set (CPt W))
  let b (z: X × CPt W):=T z.1 (rep z.2)
  have hn: ∀ z ∈ D,b z ≠ 0:=fun z hz ↦ h.embed _ hz.1 (rep_ne _)
  let f (z: X × CPt W):=(z.1,ray (b z))
  let l (z: X × CPt W) (hz: z ∈ D): ProjR P:=
    ⟨f z,rep_ray_fix (hn _ hz) (h.fix _ hz.1 _)⟩
  obtain ⟨x,hx⟩:=ho
  let g z:=if hz: z ∈ D then l z hz else l (x,ray 0) ⟨hx,trivial⟩
  have eq: ∀ z,∀ hz: z ∈ D,g z = l z hz:=fun z hz ↦ dif_pos hz
  refine ⟨g,⟨h.opn.prod isOpen_univ,?_,?_⟩,?_,?_⟩
  · have hf:=firstH h.opn (isOpen_univ (X:=CPt W))
    have hc:=((rep_line.pull (secondH h.opn isOpen_univ)).map hf.src
      (h.ct.comp hf.cont hf.maps) hn).ray hf.src
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (hf.cont.prodMk hc.cont).congr fun z hz ↦ by rw [comp_apply,eq z hz]; rfl
  · intro z hz
    rw [eq z hz]
    exact hz.1
  · intro p hp
    rw [comp_apply,eq _ (show coord P A p ∈ D from ⟨hp,trivial⟩)]
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have e:=(h.ta _ hp (tautR P p)).trans p.property
    change ray (T (baseR P p) (rep (ray (A (baseR P p) (tautR P p))))) = p.val.2
    rw [ray_map_ray _ (h.read _ hp) (e.symm ▸ rep_ne _),e,ray_rep]
  · intro z hz
    rw [comp_apply,eq _ hz]
    refine Prod.ext rfl ?_
    change ray (A z.1 (rep (ray (T z.1 (rep z.2))))) = z.2
    rw [ray_map_ray _ (hn _ hz) (by rw [h.at_id _ hz.1]; exact rep_ne _),
      h.at_id _ hz.1,ray_rep]
variable [TopologicalSpace.MetrizableSpace X] [FiniteDimensional ℂ W]
lemma overR (hd: Module.finrank ℂ W = r+1) (n: ℕ):
    Over n (pwt r) (baseR_cont P) (fun i ↦ xiR P ^ i.val) O:=by
  intro U hu hi
  by_cases e: U.Nonempty
  · have k:=h.sub hu hi
    obtain ⟨g,hg,he,he'⟩:=k.back e
    have m:=PB.change _ (Arrow.pre (baseR_cont P) hu) k.chart
      (act_equiv _ hg he he') (fun _ _ ↦ rfl) (ray_basis hu hd n)
    rw [k.coord_arrow] at m
    simpa only [map_pow] using! m
  rw [not_nonempty_iff_eq_empty] at e
  subst U
  intro p hp y _
  refine ⟨fun _ ↦ 0,⟨fun i ↦ .inr rfl,?_⟩,fun x _ ↦ funext fun i ↦ H_empty (x i)⟩
  simp only [exH,map_zero,zero_mul,Finset.sum_const_zero]
  exact (H_empty y).symm
end FrameR
variable {P: X → V →L[ℂ] V}
def ChartsR (P: X → V →L[ℂ] V) (W: Type) [NormedAddCommGroup W]
    [InnerProductSpace ℂ W]:=
  ∃ (ι: Type) (D: ι → Set X) (s: Finset ι),univ ⊆ ⋃ i ∈ s,D i ∧
    ∀ i,∃ (A: X → V →L[ℂ] W),∃ T,FrameR P (D i) A T
lemma ChartsR.basis [TopologicalSpace.MetrizableSpace X] [Nontrivial W]
    [FiniteDimensional ℂ W] (h: ChartsR P W) (hd: Module.finrank ℂ W = r+1)
    (n: ℕ): PB n r (Arrow.all (baseR_cont P)) (xiR P):=by
  obtain ⟨ι,D,s,hs,he⟩:=h
  choose A T ht using he
  exact hb_cover (w:=pwt r) (fun i ↦ (xiR_pure P).pow i.val) D
    (fun i ↦ (ht i).opn) (fun i ↦ (ht i).overR hd n) s hs
lemma ChartsR.pull {Y: Type} [TopologicalSpace Y] (h: ChartsR P W)
    {f: Y → X} (hf: Continuous f): ChartsR (P ∘ f) W:=by
  obtain ⟨ι,D,s,hs,he⟩:=h
  refine ⟨ι,fun i ↦ f ⁻¹' D i,s,fun y _ ↦ ?_,fun i ↦ ?_⟩
  · obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp (hs (mem_univ (f y)))
    exact mem_iUnion₂.mpr ⟨i,hi,hy⟩
  obtain ⟨A,T,k⟩:=he i
  have l:=Arrow.pre hf k.opn
  exact ⟨A ∘ f,T ∘ f,l.src,k.ca.comp l.cont l.maps,k.ct.comp l.cont l.maps,
    fun _ hx ↦ k.at_id _ hx,fun _ hx ↦ k.ta _ hx⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open Module
section
variable {A V W Z: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {x: A}
lemma complex_eval {f: A → V →L[ℂ] W} {g: A → V}
    (hf: ContDiffAt ℝ ∞ f x) (hg: ContDiffAt ℝ ∞ g x):
    ContDiffAt ℝ ∞ (fun a ↦ f a (g a)) x:=by
  have h: ContDiff ℂ ∞ (fun p: (V →L[ℂ] W) × V ↦ p.1 p.2):=
    contDiff_fst.clm_apply contDiff_snd
  exact (h.restrict_scalars ℝ).contDiffAt.comp x (hf.prodMk hg)
lemma complex_comp {f: A → W →L[ℂ] Z} {g: A → V →L[ℂ] W}
    (hf: ContDiffAt ℝ ∞ f x) (hg: ContDiffAt ℝ ∞ g x):
    ContDiffAt ℝ ∞ (fun a ↦ f a ∘L g a) x:=by
  have h: ContDiff ℂ ∞ (fun p: (W →L[ℂ] Z) × (V →L[ℂ] W) ↦ p.1 ∘L p.2):=
    contDiff_fst.clm_comp contDiff_snd
  exact (h.restrict_scalars ℝ).contDiffAt.comp x (hf.prodMk hg)
lemma complex_inv [FiniteDimensional ℂ V] {f: A → V →L[ℂ] V}
    (hf: ContDiffAt ℝ ∞ f x) (hi: Injective (f x)):
    ContDiffAt ℝ ∞ (fun a ↦ (f a).inverse) x ∧
      (f x) ∘L (f x).inverse = ContinuousLinearMap.id ℂ V:=by
  have hi': Injective (f x).toLinearMap:=hi
  have h: (f x).IsInvertible:=⟨ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.mpr hi') (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp hi')),rfl⟩
  exact ⟨((h.contDiffAt_map_inverse (n:=∞)).restrict_scalars ℝ).comp x hf,h.self_comp_inverse⟩
end
variable {X: Type} [TopologicalSpace X] {A: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W]
abbrev PFib (P: X → V →L[ℂ] V):={z: X × CPt V // P z.1 ∘L z.2.val = z.2.val}
def foot {P: X → V →L[ℂ] V} (p: PFib P):=p.val.1
def lineP {P: X → V →L[ℂ] V} (p: PFib P):=p.val.2
lemma pfib_eq {p: CPt V} {P: V →L[ℂ] V}:
    P ∘L p.val = p.val ↔ P (rep p) = rep p:=by
  constructor
  · intro e
    have h:=DFunLike.congr_fun e (rep p)
    simpa only [ContinuousLinearMap.comp_apply,rep_fix] using h
  intro e
  ext v
  rw [ContinuousLinearMap.comp_apply,rep_apply,map_smul,e]
structure PFData (R: AtlasF X A) (P: X → V →L[ℂ] V)
    (W: Type) [NormedAddCommGroup W] [NormedSpace ℂ W]: Prop where
  sm: ∀ x,R.Smooth P x
  ct: Continuous P
  idem: ∀ x v,P x (P x v) = P x v
  dim: ∀ x,finrank ℂ (P x).range = finrank ℂ (ℂ × W)
variable {R: AtlasF X A} {P: X → V →L[ℂ] V}
structure PFLocal (R: AtlasF X A) (P: X → V →L[ℂ] V)
    (W: Type) [NormedAddCommGroup W] [NormedSpace ℂ W] (p: PFib P) where
  O: Set X
  opn: IsOpen O
  mem: foot p ∈ O
  incl: O ⊆ (R.e (foot p)).source
  L: V →L[ℂ] ℂ × W
  T: X → (ℂ × W) →L[ℂ] V
  sm: ∀ y ∈ O,R.Smooth T y
  ct: ContinuousOn T O
  fix: ∀ y ∈ O,∀ w,P y (T y w) = T y w
  lt: ∀ y ∈ O,∀ w,L (T y w) = w
  tl: ∀ y ∈ O,∀ v,P y v = v → T y (L v) = v
  center: L (rep (lineP p)) = (1,0)
lemma pf_left (h: PFData R P W) (p: PFib P):
    ∃ (L: V →L[ℂ] ℂ × W) (F: (ℂ × W) →L[ℂ] V),
      L (rep (lineP p)) = (1,0) ∧ ∀ w,L (P (foot p) (F w)) = w:=by
  let x:=foot p
  have he: P x (rep (lineP p)) = rep (lineP p):=pfib_eq.mp p.property
  let b: (P x).range:=⟨rep (lineP p),_,he⟩
  have hn: b ≠ 0:=fun e ↦ rep_ne _ (congrArg Subtype.val e)
  let M: (P x).range ≃L[ℂ] ℂ × W:=ContinuousLinearEquiv.ofFinrankEq (h.dim x)
  obtain ⟨U,hU⟩:=SeparatingDual.exists_continuousLinearEquiv_apply_eq (R:=ℂ)
    (show M b ≠ 0 by simpa using hn) (show ((1:ℂ),(0:W)) ≠ 0 by simp)
  let D:=M.trans U
  refine ⟨D.toContinuousLinearMap ∘L (P x).rangeRestrict,
    (P x).range.subtypeL ∘L D.symm.toContinuousLinearMap,?_,fun w ↦ ?_⟩
  · change D ((P x).rangeRestrict (rep (lineP p))) = _
    rw [show (P x).rangeRestrict (rep (lineP p)) = b from Subtype.ext he]
    exact hU
  have f (v: (P x).range): P x v = v:=by
    obtain ⟨v,u,hu⟩:=v
    change P x u = v at hu
    subst v
    exact h.idem x u
  change D ((P x).rangeRestrict (P x (D.symm w))) = w
  rw [f,show (P x).rangeRestrict (D.symm w) = D.symm w from Subtype.ext (f _)]
  exact D.apply_symm_apply w
def pf_local (h: PFData R P W) (p: PFib P): PFLocal R P W p:=by
  let L:=(pf_left h p).choose
  let F:=(pf_left h p).choose_spec.choose
  have hf: L (rep (lineP p)) = (1,0) ∧ ∀ w,L (P (foot p) (F w)) = w:=
    (pf_left h p).choose_spec.choose_spec
  let D y:=L ∘L P y ∘L F
  let T y:=(P y ∘L F) ∘L (D y).inverse
  let O:=(R.e (foot p)).source ∩ {y | Injective (D y)}
  have hc: Continuous D:=continuous_const.clm_comp (h.ct.clm_comp continuous_const)
  have ho: IsOpen O:=(R.e _).open_source.inter
    (ContinuousLinearMap.isOpen_injective.preimage hc)
  have hi (y) (hy: y ∈ O):
      R.Smooth T y ∧ D y ∘L (D y).inverse = ContinuousLinearMap.id ℂ (ℂ × W):=by
    have hg: R.Smooth (fun z ↦ P z ∘L F) y:=complex_comp (h.sm y) contDiffAt_const
    have hd: R.Smooth D y:=complex_comp contDiffAt_const hg
    have hi: Injective ((D ∘ (R.e y).symm) (R.e y y)):=by
      rw [comp_apply,(R.e y).left_inv (R.mem _)]
      exact hy.2
    have hh:=complex_inv hd hi
    simp only [comp_apply,(R.e y).left_inv (R.mem _)] at hh
    exact ⟨complex_comp hg hh.1,hh.2⟩
  have fix (y) (w): P y (T y w) = T y w:=h.idem _ _
  have lt (y) (hy: y ∈ O) (w): L (T y w) = w:=DFunLike.congr_fun (hi y hy).2 w
  refine ⟨O,ho,⟨R.mem _,LeftInverse.injective (show LeftInverse id (D (foot p)) from hf.2)⟩,
    inter_subset_left,L,T,fun y hy ↦ (hi y hy).1,?_,fun y _ ↦ fix y,lt,?_,hf.1⟩
  · intro y hy
    let:=R.chart
    exact ((R.smooth_iff _ _).mp (hi y hy).1).continuousAt.continuousWithinAt
  · intro y hy v hv
    have inj: Injective (T y):=LeftInverse.injective (show LeftInverse L (T y) from lt y hy)
    have e: (T y).range = (P y).range:=by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨w,rfl⟩
        exact ⟨_,fix y w⟩
      exact (LinearMap.finrank_range_of_inj (f:=(T y).toLinearMap) inj).trans (h.dim y).symm
    obtain ⟨w,hw⟩:=(show v ∈ (T y).range by rw [e]; exact ⟨v,hv⟩)
    change T y w = v at hw
    rw [← hw,lt y hy]
namespace PFLocal
variable {p: PFib P} (e: PFLocal R P W p)
def pick:=ContinuousLinearMap.fst ℂ ℂ W ∘L e.L
def vec (x: X) (w: W):=e.T x (1,w)
lemma vec_pick {x: X} (hx: x ∈ e.O) (w: W): e.pick (e.vec x w) = 1:=
  congrArg Prod.fst (e.lt x hx (1,w))
lemma vec_ne {x: X} (hx: x ∈ e.O) (w: W): e.vec x w ≠ 0:=by
  intro hz
  exact one_ne_zero ((e.vec_pick hx w).symm.trans (by rw [hz,map_zero]))
lemma vec_unit {x: X} (hx: x ∈ e.O) (w: W):
    unitR e.pick (ray (e.vec x w)) = e.vec x w:=by
  have h:=unitR_ray (f:=e.pick) (e.vec_ne hx w) (by rw [e.vec_pick hx]; exact one_ne_zero)
  rwa [e.vec_pick hx,one_smul] at h
lemma vec_fix {q: PFib P} (hx: foot q ∈ e.O) (hr: lineP q ∈ region e.pick):
    e.vec (foot q) (e.L (unitR e.pick (lineP q))).2 = unitR e.pick (lineP q):=by
  have h: (e.L (unitR e.pick (lineP q))).1 = 1:=(unitR_id hr).1
  rw [vec,← h,Prod.mk.eta]
  apply e.tl _ hx
  rw [unitR,map_smul,show P (foot q) (rep (lineP q)) = rep (lineP q) from pfib_eq.mp q.property]
end PFLocal
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X: Type} [TopologicalSpace X] {A: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W]
variable {R: AtlasF X A} {P: X → V →L[ℂ] V}
namespace PFLocal
variable {p q b: PFib P} (e: PFLocal R P W p)
def a (_e: PFLocal R P W p):=R.e (foot p)
def dom: Set (PFib P):=foot ⁻¹' e.O ∩ lineP ⁻¹' region e.pick
def ran: Set (A × W):=Prod.fst ⁻¹' (e.a '' e.O)
def go (z: PFib P):=(e.a (foot z),(e.L (unitR e.pick (lineP z))).2)
def atVec (z: A × W):=e.vec (e.a.symm z.1) z.2
lemma go_mem {z: PFib P} (hz: z ∈ e.dom): e.go z ∈ e.ran:=
  ⟨_,hz.1,rfl⟩
lemma ran_mem {z: A × W} (hz: z ∈ e.ran): e.a.symm z.1 ∈ e.O ∧ z.1 ∈ e.a.target:=by
  obtain ⟨x,hx,he⟩:=hz
  change e.a x = z.1 at he
  rw [← he,e.a.left_inv (e.incl hx)]
  exact ⟨hx,e.a.map_source (e.incl hx)⟩
lemma at_ne {z: A × W} (hz: z ∈ e.ran): e.atVec z ≠ 0:=
  e.vec_ne (e.ran_mem hz).1 _
lemma at_P {z: A × W} (hz: z ∈ e.ran):
    P (e.a.symm z.1) ∘L (ray (e.atVec z)).val = (ray (e.atVec z)).val:=by
  rw [ray_val (e.at_ne hz)]
  ext w
  rw [ContinuousLinearMap.comp_apply,rproj_apply,map_smul]
  exact congrArg _ (e.fix _ (e.ran_mem hz).1 (1,z.2))
open Classical in
def back (z: A × W): PFib P:=
  if h: z ∈ e.ran then ⟨(e.a.symm z.1,ray (e.atVec z)),e.at_P h⟩ else p
lemma back_val {z: A × W} (h: z ∈ e.ran):
    (e.back z).val = (e.a.symm z.1,ray (e.atVec z)):=by simp [back,h]
lemma back_mem {z: A × W} (h: z ∈ e.ran): e.back z ∈ e.dom:=by
  change (e.back z).val.1 ∈ e.O ∧ (e.back z).val.2 ∈ region e.pick
  rw [e.back_val h]
  refine ⟨(e.ran_mem h).1,(region_ray _ (e.at_ne h)).mpr ?_⟩
  rw [atVec,e.vec_pick (e.ran_mem h).1]
  exact one_ne_zero
lemma at_go (h: b ∈ e.dom): e.atVec (e.go b) = unitR e.pick (lineP b):=by
  simp only [go,atVec,e.a.left_inv (e.incl h.1)]
  exact e.vec_fix h.1 h.2
lemma left (h: b ∈ e.dom): e.back (e.go b) = b:=by
  apply Subtype.ext
  rw [e.back_val (e.go_mem h),e.at_go h,(unitR_id h.2).2]
  simp only [go,e.a.left_inv (e.incl h.1)]
  rfl
lemma right {z: A × W} (h: z ∈ e.ran): e.go (e.back z) = z:=by
  have hz:=e.ran_mem h
  simp only [go,foot,lineP,e.back_val h,e.a.right_inv hz.2,atVec,e.vec_unit hz.1]
  rw [vec,e.lt _ hz.1]
lemma dom_open: IsOpen e.dom:=
  (e.opn.preimage (continuous_subtype_val.fst)).inter
    ((region_open e.pick).preimage continuous_subtype_val.snd)
lemma ran_open: IsOpen e.ran:=
  (e.a.isOpen_image_of_subset_source e.opn e.incl).preimage continuous_fst
lemma cont_go: ContinuousOn e.go e.dom:=by
  intro z hz
  have hf: Continuous (foot (P:=P)):=continuous_subtype_val.fst
  have hl: Continuous (lineP (P:=P)):=continuous_subtype_val.snd
  exact (((e.a.continuousAt (e.incl hz.1)).comp hf.continuousAt).prodMk
    (e.L.continuous.continuousAt.comp ((unitR_cont hz.2).1.comp hl.continuousAt)).snd).continuousWithinAt
lemma cont_back: ContinuousOn e.back e.ran:=by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  apply ContinuousOn.congr (f:=fun z: A × W ↦ (e.a.symm z.1,ray (e.atVec z))) _
    (fun _ h ↦ e.back_val h)
  intro z hz
  have h:=e.ran_mem hz
  have ha:=(e.a.continuousAt_symm h.2).comp (continuousAt_fst (p:=z))
  have hv: ContinuousAt e.atVec z:=
    ((e.ct.continuousAt (e.opn.mem_nhds h.1)).comp (f:=e.a.symm ∘ Prod.fst) ha).clm_apply
      (continuousAt_const.prodMk continuousAt_snd)
  exact (ha.prodMk ((ray_cont (e.at_ne hz)).comp hv)).continuousWithinAt
def home: OpenPartialHomeomorph (PFib P) (A × W) where
  source:=e.dom
  target:=e.ran
  toFun:=e.go
  invFun:=e.back
  map_source' _:=e.go_mem
  map_target' _:=e.back_mem
  left_inv' _:=e.left
  right_inv' _:=e.right
  open_source:=e.dom_open
  open_target:=e.ran_open
  continuousOn_toFun:=e.cont_go
  continuousOn_invFun:=e.cont_back
lemma src: p ∈ e.home.source:=by
  refine ⟨e.mem,?_⟩
  change (e.L (rep (lineP p))).1 ≠ 0
  rw [e.center]
  exact one_ne_zero
lemma sm_vec (h: b ∈ e.dom): ContDiffAt ℝ ∞ e.atVec (e.go b):=
  by
    have ht: ContDiffAt ℝ ∞ ((e.T ∘ e.a.symm) ∘ Prod.fst) (e.go b):=
      ((e.sm _ h.1).inChart (e.incl h.1)).comp (e.go b) contDiffAt_fst
    exact complex_eval ht (contDiffAt_const.prodMk contDiffAt_snd)
variable (d: PFLocal R P W q)
def swapW (v: V):=(d.pick v)⁻¹ • (d.L v).2
lemma swapW_sm {v: V} (h: d.pick v ≠ 0): ContDiffAt ℂ ∞ d.swapW v:=
  (d.pick.contDiff.contDiffAt.inv h).smul d.L.contDiff.contDiffAt.snd
lemma swapEq (he: b ∈ e.dom) (hd: b ∈ d.dom):
    d.go ∘ e.back =ᶠ[𝓝 (e.go b)] fun z ↦ (d.a (e.a.symm z.1),d.swapW (e.atVec z)):=by
  have hh: e.back (e.go b) ∈ d.dom:=by rwa [e.left he]
  filter_upwards [e.ran_open.mem_nhds (e.go_mem he),
    (e.cont_back.continuousAt (e.ran_open.mem_nhds (e.go_mem he))).eventually
      (d.dom_open.mem_nhds hh)] with z hz hw
  have hw': (e.back z).val.2 ∈ region d.pick:=hw.2
  rw [e.back_val hz] at hw'
  have hn:=(region_ray d.pick (e.at_ne hz)).mp hw'
  have hv:=unitR_ray (e.at_ne hz) hn
  have heq:=congrArg d.L hv
  rw [map_smul] at heq
  simp only [comp_apply,go,lineP,foot,e.back_val hz,swapW,← heq,Prod.smul_snd,inv_smul_smul₀ hn]
lemma pick_ne (he: b ∈ e.dom) (hd: b ∈ d.dom): d.pick (e.atVec (e.go b)) ≠ 0:=by
  apply (region_ray _ (e.at_ne (e.go_mem he))).mp
  rw [e.at_go he,(unitR_id he.2).2]
  exact hd.2
lemma swap_smooth (he: b ∈ e.dom) (hd: b ∈ d.dom):
    ContDiffAt ℝ ∞ (d.go ∘ e.back) (e.go b):=by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (e.swapEq d he hd)
  have h:=(R.shift (foot p) (foot q) (foot b) (e.incl he.1) (d.incl hd.1)).1
  exact (h.comp (e.go b) contDiffAt_fst).prodMk
    (((d.swapW_sm (e.pick_ne d he hd)).restrict_scalars ℝ).comp _ (e.sm_vec he))
lemma swap_fiber (he: b ∈ e.dom) (hd: b ∈ d.dom):
    ContDiffAt ℂ ∞ (fun w ↦ (d.go (e.back ((e.go b).1,w))).2) (e.go b).2:=by
  let x:=(e.go b).1
  have ha: ContDiffAt ℂ ∞ (fun w ↦ e.atVec (x,w)) (e.go b).2:=
    (e.T (e.a.symm x)).contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  refine ((d.swapW_sm (e.pick_ne d he hd)).comp (e.go b).2 ha).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_const.prodMk continuousAt_id:
    ContinuousAt (fun w ↦ (x,w)) (e.go b).2).eventually (e.swapEq d he hd)] with w hw
  exact congrArg Prod.snd hw
end PFLocal
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X: Type} [TopologicalSpace X] {A: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W]
variable {R: AtlasF X A} {P: X → V →L[ℂ] V}
lemma Up.complex {f g: W → W} {z: W} (h: ContDiffAt ℂ ∞ f z)
    (hg: ContDiffAt ℂ ∞ g (f z)) (hi: g ∘ f =ᶠ[𝓝 z] _root_.id): Up f z:=by
  let D:=fderiv ℂ f z
  have hd:=(h.differentiableAt (by simp)).hasFDerivAt
  have hh:=(hg.differentiableAt (by simp)).hasFDerivAt.comp z hd
  have he:=(hh.congr_of_eventuallyEq hi.symm).unique (hasFDerivAt_id (𝕜:=ℂ) z)
  have hn: LinearMap.det D.toLinearMap ≠ 0:=by
    have e:=congrArg (fun L: W →L[ℂ] W ↦ LinearMap.det L.toLinearMap) he
    change LinearMap.det ((fderiv ℂ g (f z)).toLinearMap.comp D.toLinearMap) =
      LinearMap.det (LinearMap.id: W →ₗ[ℂ] W) at e
    rw [LinearMap.det_comp,LinearMap.det_id] at e
    exact right_ne_zero_of_mul (ne_zero_of_eq_one e)
  refine ⟨h.restrict_scalars ℝ,?_⟩
  rw [(hd.restrictScalars ℝ).fderiv]
  change 0 < LinearMap.det (D.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply]
  exact Complex.normSq_pos.mpr hn
lemma lift_base_up {F: A × W → A × W} {z: A × W} {g: A → A}
    (hs: ContDiffAt ℝ ∞ F z) (hg: Up g (F z).1)
    (he: ∀ᶠ u in 𝓝 z,g (F u).1 = u.1)
    (hf: Up (fun w ↦ (F (z.1,w)).2) z.2): Up F z:=by
  let L:=Prod.map g (id: W → W)
  have hl: Up L (F z):=hg.prod (Up.id _)
  have h: Up (L ∘ F) z:=(slice_up (hl.1.comp z hs) he).mpr hf
  have hd:=h.2
  rw [fderiv_comp _ hl.diff (hs.differentiableAt (by simp))] at hd
  change 0 < LinearMap.det ((fderiv ℝ L (F z)).toLinearMap.comp
    (fderiv ℝ F z).toLinearMap) at hd
  rw [LinearMap.det_comp] at hd
  exact ⟨hs,pos_of_mul_pos_right hd hl.2.le⟩
namespace PFLocal
variable {p q b: PFib P} (e: PFLocal R P W p) (d: PFLocal R P W q)
lemma swap_first (he: b ∈ e.dom) (hd: b ∈ d.dom):
    ∀ᶠ z in 𝓝 (e.go b),(d.go (e.back z)).1 = d.a (e.a.symm z.1):=
  (e.swapEq d he hd).mono fun _ h ↦ congrArg Prod.fst h
lemma fiber_first (he: b ∈ e.dom) (hd: b ∈ d.dom):
    ∀ᶠ w in 𝓝 (e.go b).2,(d.go (e.back ((e.go b).1,w))).1 = (d.go b).1:=by
  have hc: ContinuousAt (fun w ↦ ((e.go b).1,w)) (e.go b).2:=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually (e.swap_first d he hd)] with w hw
  rw [hw]
  simp only [go,e.a.left_inv (e.incl he.1)]
lemma swap_up (he: b ∈ e.dom) (hd: b ∈ d.dom): Shift e.home d.home b:=by
  let F:=d.go ∘ e.back
  let g:=e.a ∘ d.a.symm
  have hg: Up g (F (e.go b)).1:=by
    simp only [F,comp_apply,e.left he]
    exact R.shift _ _ _ (d.incl hd.1) (e.incl he.1)
  apply lift_base_up (e.swap_smooth d he hd) hg
  · have hr:=e.a.continuousAt_symm (e.a.map_source (e.incl he.1))
    rw [ContinuousAt,e.a.left_inv (e.incl he.1)] at hr
    have hc: Tendsto (e.a.symm ∘ Prod.fst) (𝓝 (e.go b)) (𝓝 (foot b)):=
      hr.comp continuousAt_fst
    filter_upwards [e.swap_first d he hd,hc.eventually (d.a.eventually_left_inverse
      (d.incl hd.1)),e.ran_open.mem_nhds (e.go_mem he)] with z hz hw ht
    change e.a (d.a.symm (d.go (e.back z)).1) = _
    rw [hz,show d.a.symm (d.a (e.a.symm z.1)) = e.a.symm z.1 from hw,e.a.right_inv (e.ran_mem ht).2]
  · let f (w: W):=(d.go (e.back ((e.go b).1,w))).2
    let j (w: W):=(e.go (d.back ((d.go b).1,w))).2
    have h: f (e.go b).2 = (d.go b).2:=by simp only [f,Prod.mk.eta,e.left he]
    have hj: ContDiffAt ℂ ∞ j (f (e.go b).2):=h.symm ▸ d.swap_fiber e hd he
    apply Up.complex (e.swap_fiber d he hd) hj
    have hc: ContinuousAt (fun w ↦ ((e.go b).1,w)) (e.go b).2:=
      continuousAt_const.prodMk continuousAt_id
    have hb: e.back (e.go b) ∈ d.dom:=by rwa [e.left he]
    have ht:=e.cont_back.continuousAt (e.ran_open.mem_nhds (e.go_mem he))
    filter_upwards [e.fiber_first d he hd,hc.eventually (e.ran_open.mem_nhds (e.go_mem he)),
      hc.eventually (ht.eventually (d.dom_open.mem_nhds hb))] with w hw hr hm
    change (e.go (d.back ((d.go b).1,(d.go (e.back ((e.go b).1,w))).2))).2 = w
    rw [← hw,Prod.mk.eta,d.left hm,e.right hr]
end PFLocal
def PFData.atlas (h: PFData R P W): AtlasF (PFib P) (A × W) where
  e p:=(pf_local h p).home
  mem p:=(pf_local h p).src
  shift p q _:=(pf_local h p).swap_up (pf_local h q)
lemma rproj_sm {v: V} (hv: v ≠ 0): ContDiffAt ℝ ∞ rproj v:=by
  let L: V →L[ℝ] V →L[ℂ] ℂ:=
    { toFun:=innerSL ℂ
      map_add':=map_add _
      map_smul':=by
        intro c w
        ext u
        change inner ℂ (c • w) u = c • inner ℂ w u
        rw [← Complex.coe_smul]
        exact inner_smul_real_left w u c
      cont:=(innerSL ℂ).continuous }
  have a: ContDiffAt ℝ ∞ (fun x: V ↦ (inner ℂ x x)⁻¹) v:=
    (contDiffAt_id.inner ℂ contDiffAt_id).inv (inner_self_ne_zero.mpr hv)
  let B: (V →L[ℂ] ℂ) →L[ℂ] V →L[ℂ] V →L[ℂ] V:=ContinuousLinearMap.smulRightL ℂ V V
  have ht: ContDiff ℂ ∞ B:=ContinuousLinearMap.contDiff (𝕜:=ℂ)
    (F:=V →L[ℂ] V →L[ℂ] V) B
  have h:=(ht.restrict_scalars ℝ).contDiffAt.comp v L.contDiff.contDiffAt
  have k:=complex_eval h (contDiffAt_id (x:=v))
  exact a.smul k
def pQ (p: PFib P):=(lineP p).val
lemma PFData.smQ (h: PFData R P W) (p: PFib P): h.atlas.Smooth pQ p:=by
  let e:=pf_local h p
  have he: p ∈ e.dom:=e.src
  refine ((rproj_sm (e.at_ne (e.go_mem he))).comp _ (e.sm_vec he)).congr_of_eventuallyEq ?_
  filter_upwards [e.ran_open.mem_nhds (e.go_mem he)] with z hz
  change (e.back z).val.2.val = rproj (e.atVec z)
  rw [e.back_val hz,ray_val (e.at_ne hz)]
variable {F: Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f: X → F}
lemma PFData.base_eq (h: PFData R P W) (f: X → F) (p: PFib P):
    (f ∘ foot) ∘ (h.atlas.e p).symm =ᶠ[𝓝 (h.atlas.e p p)]
      (f ∘ (R.e (foot p)).symm) ∘ Prod.fst:=by
  let e:=pf_local h p
  filter_upwards [e.ran_open.mem_nhds (e.go_mem (z:=p) e.src)] with z hz
  change f (e.back z).val.1 = _
  rw [e.back_val hz]
  rfl
lemma PFData.sm_base (h: PFData R P W) (hf: ∀ x,R.Smooth f x) (p: PFib P):
    h.atlas.Smooth (f ∘ foot) p:=
  ((show ContDiffAt ℝ ∞ _ _ from hf (foot p)).comp (h.atlas.e p p)
    contDiffAt_fst).congr_of_eventuallyEq (h.base_eq f p)
lemma PFData.d_base (h: PFData R P W) (hf: ∀ x,R.Smooth f x) (p: PFib P):
    h.atlas.der (f ∘ foot) p = R.der f (foot p) ∘L ContinuousLinearMap.fst ℝ A W:=by
  exact (((hf (foot p)).has.comp (h.atlas.e p p) hasFDerivAt_fst).congr_of_eventuallyEq
    (h.base_eq f p)).fderiv
namespace PFLocal
variable {p: PFib P} (e: PFLocal R P W p)
lemma go_center: e.go p = (e.a (foot p),0):=by
  have hk: e.pick (rep (lineP p)) = 1:=congrArg Prod.fst e.center
  simp only [go,unitR,hk,inv_one,one_smul,e.center]
lemma at_center (w: W): e.atVec (e.a (foot p),w) = e.T (foot p) (1,w):=by
  simp only [atVec,vec,e.a.left_inv (e.incl e.mem)]
lemma rep_center: e.T (foot p) (1,0) = rep (lineP p):=
  e.center ▸ e.tl _ e.mem _ (pfib_eq.mp p.property)
lemma slice_fix: ∀ᶠ w in 𝓝 (0:W),
    pQ (e.back (e.a (foot p),w)) (e.T (foot p) (1,w)) = e.T (foot p) (1,w):=by
  have hr:=e.ran_open.mem_nhds (e.go_mem (z:=p) e.src)
  rw [e.go_center] at hr
  have hc: ContinuousAt (fun w ↦ (e.a (foot p),w)) (0:W):=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually hr] with w hw
  let v:=e.atVec (e.a (foot p),w)
  have hv: v ≠ 0:=e.at_ne hw
  change (e.back _).val.2.val _ = _
  rw [e.back_val hw,← e.at_center w,ray_val hv,rproj_apply]
  change rat v v • v = v
  rw [rat_self hv,one_smul]
end PFLocal
lemma PFData.dQ (h: PFData R P W) (p: PFib P) (w: W):
    let t:=(pf_local h p).T (foot p) (0,w)
    pQ p t + (h.atlas.der pQ p (0,w)) (rep (lineP p)) = t:=by
  let e:=pf_local h p
  let a:=e.a (foot p)
  let T:=e.T (foot p)
  let D:=h.atlas.der pQ p
  have hq: HasFDerivAt (pQ ∘ e.back) D (a,0):=by
    rw [show (a,(0:W)) = e.go p from e.go_center.symm]
    exact (h.smQ p).has
  let L:=ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have hl:=L.hasFDerivAt.comp (0:W) (hq.comp 0 (hasFDerivAt_prodMk_right a 0))
  have ht:=(T.hasFDerivAt.comp (0:W) (hasFDerivAt_prodMk_right (1:ℂ) 0)).restrictScalars ℝ
  have hd:=((hl.clm_apply ht).congr_of_eventuallyEq (e.slice_fix.mono fun _ h ↦ h.symm)).unique ht
  have he: e.back (a,0) = p:=by
    rw [show (a,(0:W)) = e.go p from e.go_center.symm]
    exact e.left e.src
  have z:=DFunLike.congr_fun hd w
  change pQ (e.back (a,0)) (T (0,w)) + D (0,w) (T (1,0)) = T (0,w) at z
  rw [he,show T (1,0) = _ from e.rep_center] at z
  exact z
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X: Type} [TopologicalSpace X] {A: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W]
variable {R: AtlasF X A} {P: X → V →L[ℂ] V}
def vs (p: PFib P):={Z: V →L[ℂ] V | P (foot p) ∘L Z ∘L pQ p = Z}
def vop (p: PFib P): ((V →L[ℂ] V) × ℂ) →L[ℝ] (V →L[ℂ] V):=
  LinearMap.toContinuousLinearMap
    { toFun:=fun z ↦ P (foot p) ∘L z.1 ∘L pQ p + z.2 • pQ p
      map_add':=by
        intro u v
        simp only [Prod.fst_add,Prod.snd_add,ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add,add_smul]
        abel
      map_smul':=by
        intro c v
        simp only [Prod.smul_fst,Prod.smul_snd,ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul,smul_assoc,RingHom.id_apply,smul_add] }
lemma PFData.vop_ct (h: PFData R P W): Continuous (vop (P:=P)):=by
  have hq: Continuous (pQ (P:=P)):=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  refine continuous_clm_apply.mpr fun z ↦ ?_
  exact ((h.ct.comp (continuous_fst.comp continuous_subtype_val)).clm_comp
    ((continuous_const (y:=z.1)).clm_comp hq)).add ((continuous_const (y:=z.2)).smul hq)
lemma PFData.vop_mem (h: PFData R P W) (p: PFib P) (z): vop p z ∈ vs p:=by
  have hf: ∀ w,P (foot p) (pQ p w) = pQ p w:=DFunLike.congr_fun p.property
  have hh (w): pQ p (pQ p w) = pQ p w:=by
    simp only [pQ,rep_apply (lineP p) w,map_smul,rep_fix]
  change P (foot p) ∘L (vop p z) ∘L pQ p = vop p z
  ext w
  change P (foot p) (P (foot p) (z.1 (pQ p (pQ p w))) + z.2 • pQ p (pQ p w)) =
    P (foot p) (z.1 (pQ p w)) + z.2 • pQ p w
  rw [hh,map_add,h.idem,map_smul,hf]
namespace PFLocal
variable {p: PFib P} (e: PFLocal R P W p)
def posV (Z: V →L[ℂ] V):=e.L (Z (rep (lineP p)))
lemma posV_inj: InjOn e.posV (vs p):=by
  have aux (Z: V →L[ℂ] V) (hz: Z ∈ vs p) (w: V):
      Z w = rat (rep (lineP p)) w • e.T (foot p) (e.posV Z):=by
    have he (v: V): P (foot p) (Z (pQ p v)) = Z v:=DFunLike.congr_fun hz v
    have hv:=he (rep (lineP p))
    rw [pQ,rep_fix] at hv
    rw [posV,e.tl _ e.mem _ hv,← he w,pQ,rep_apply,map_smul,map_smul,hv]
  intro Z hz Z' hz' hc
  ext w
  rw [aux _ hz,aux _ hz',hc]
end PFLocal
namespace PFData
variable (h: PFData R P W) (p: PFib P)
def vder (a: A) (z: W × ℂ):=vop p (h.atlas.der pQ p (a,z.1),z.2)
lemma vder_coord (a: A) (z: W × ℂ):
    let e:=pf_local h p
    let t:=e.T (foot p) (0,z.1)
    e.posV (h.vder p a z) =
      e.posV (h.vder p a 0) + (z.2 - rat (rep (lineP p)) t,z.1):=by
  let e:=pf_local h p
  let t:=e.T (foot p) (0,z.1)
  let D:=h.atlas.der pQ p
  let v:=rep (lineP p)
  have hf: P (foot p) v = v:=pfib_eq.mp p.property
  have hq: pQ p v = v:=rep_fix _
  have he: D (0,z.1) v = t - rat v t • v:=by
    have hd: pQ p t + D (0,z.1) v = t:=h.dQ _ _
    rw [pQ,rep_apply] at hd
    exact eq_sub_of_add_eq' hd
  change e.L (P (foot p) (D (a,z.1) (pQ p v)) + z.2 • pQ p v) =
    e.L (P (foot p) (D (a,0) (pQ p v)) + (0:ℂ) • pQ p v) + (z.2 - rat v t,z.1)
  rw [hq,show (a,z.1) = (a,(0:W)) + (0,z.1) by simp,map_add D,ContinuousLinearMap.add_apply,
    he,map_add (P _),map_sub,map_smul,hf,show P (foot p) t = t from e.fix _ e.mem _,
    zero_smul,add_zero,map_add,map_add,map_sub,map_smul,map_smul,
    show e.L t = (0,z.1) from e.lt _ e.mem _,show e.L v = (1,0) from e.center]
  ext <;> simp <;> abel
lemma vder_bij (a: A): BijOn (h.vder p a) univ (vs p):=by
  let e:=pf_local h p
  have hm (z): h.vder p a z ∈ vs p:=h.vop_mem p _
  refine ⟨fun z _ ↦ hm z,?_,?_⟩
  · rintro ⟨u,x⟩ _ ⟨w,y⟩ _ he
    have aux:=congrArg e.posV he
    dsimp only [e] at aux
    rw [h.vder_coord _ _ (u,x),h.vder_coord _ _ (w,y),add_right_inj,Prod.mk.injEq] at aux
    obtain ⟨h1,h2⟩:=aux
    dsimp only at h1 h2
    subst w
    exact Prod.ext rfl (sub_left_inj.mp h1)
  · intro Z hz
    let y:=e.posV Z - e.posV (h.vder p a 0)
    let t:=e.T (foot p) (0,y.2)
    let z: W × ℂ:=(y.2,y.1 + rat (rep (lineP p)) t)
    refine ⟨z,trivial,e.posV_inj (hm z) hz ?_⟩
    dsimp only [e]
    rw [h.vder_coord]
    change e.posV (h.vder p a 0) + (y.1 + rat (rep (lineP p)) t -
      rat (rep (lineP p)) t,y.2) = e.posV Z
    rw [add_sub_cancel_right,Prod.mk.eta]
    exact add_sub_cancel _ _
end PFData
variable {F U H: Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup H] [NormedSpace ℝ H] {f: X → F} {S: X → Set H}
def Stable.liftOp (b: Stable R f U S) (p: PFib P):
    ((F × (V →L[ℂ] V)) × U × ℂ) →L[ℝ] H × (V →L[ℂ] V):=
  ((b.op (foot p)).prodMap (vop p)) ∘L
    (ContinuousLinearEquiv.prodProdProdComm ℝ F (V →L[ℂ] V) U ℂ).toContinuousLinearMap
lemma Stable.liftOp_eq (b: Stable R f U S) (h: PFData R P W) (p: PFib P)
    (z: (A × W) × U × ℂ):
    b.liftOp p (h.atlas.der (fun q ↦ (f (foot q),pQ q)) p z.1,z.2) =
      (b.op (foot p) (R.der f (foot p) z.1.1,z.2.1),h.vder p z.1.1 (z.1.2,z.2.2)):=by
  have he: h.atlas.der (fun q ↦ (f (foot q),pQ q)) p =
      (h.atlas.der (f ∘ foot) p).prod (h.atlas.der pQ p):=
    ((h.sm_base b.sm p).has.prodMk (h.smQ p).has).fderiv
  rw [he,h.d_base b.sm]
  rfl
def Stable.projective (b: Stable R f U S) (h: PFData R P W):
    Stable h.atlas (fun q ↦ (f (foot q),pQ q)) (U × ℂ) (fun q ↦ S (foot q) ×ˢ vs q) where
  sm p:=ContDiffAt.prodMk (h.sm_base b.sm p) (h.smQ p)
  op:=b.liftOp
  ct:=by
    have hb:=b.ct.comp (show Continuous (foot (P:=P)) from
      continuous_fst.comp continuous_subtype_val)
    exact ((ContinuousLinearMap.prodMapL ℝ _ _ _ _).continuous.comp
      (hb.prodMk h.vop_ct)).clm_comp continuous_const
  onto p:=by
    simp only [b.liftOp_eq h]
    have he:=b.onto (foot p)
    refine ⟨fun z _ ↦ ⟨he.mapsTo (show (z.1.1,z.2.1) ∈ univ from trivial),
      (h.vder_bij p _).mapsTo trivial⟩,?_,?_⟩
    · rintro ⟨⟨x,w⟩,u,s⟩ _ ⟨⟨y,t⟩,v,r⟩ _ eq
      obtain ⟨ef,eg⟩:=Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (show (x,u) = (y,v) from he.injOn trivial trivial ef)
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (show (w,s) = (t,r) from
        (h.vder_bij p x).injOn trivial trivial eg)
      rfl
    · rintro ⟨m,n⟩ ⟨hm,hn⟩
      obtain ⟨⟨a,u⟩,_,ha⟩:=he.surjOn hm
      obtain ⟨⟨w,z⟩,_,hw⟩:=(h.vder_bij p a).surjOn hn
      exact ⟨((a,w),u,z),trivial,Prod.ext ha hw⟩
lemma OntoSphere.projective {k: ℕ} (g: OntoSphere R k) (h: PFData R P W):
    OntoSphere h.atlas k:=by
  obtain ⟨f,hf⟩:=g
  have hs: ∀ x,R.Smooth f x:=fun x ↦ (hf x).1
  refine ⟨f ∘ foot,fun p ↦ ⟨h.sm_base hs p,(hf _).2.1,fun v hv ↦ ?_⟩⟩
  obtain ⟨w,hw⟩:=(hf (foot p)).2.2 v hv
  exact ⟨(w,0),by rw [h.d_base hs]; exact hw⟩
lemma PFData.compact [CompactSpace X] [CompactSpace (CPt V)] (h: PFData R P W):
    CompactSpace (PFib P):=by
  apply isCompact_iff_compactSpace.mp
  have hc: Continuous (fun z: X × CPt V ↦ z.2.val):=
    continuous_subtype_val.comp continuous_snd
  exact (isClosed_eq ((h.ct.comp continuous_fst).clm_comp hc) hc).isCompact
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X: Type} [TopologicalSpace X] {A: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W]
variable {R: AtlasF X A} {P: X → V →L[ℂ] V}
open Module Metric
lemma cp_compact (V: Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]: CompactSpace (CPt V):=by
  have he: ray '' sphere (0:V) 1 = univ:=by
    refine eq_univ_of_forall fun p ↦ ?_
    let c:=(‖rep p‖: ℂ)⁻¹
    have hn: c ≠ 0:=inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr (rep_ne p))
    refine ⟨c • rep p,?_,(ray_smul hn (rep_ne p)).trans (ray_rep p)⟩
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜:=ℂ) (rep_ne p)
  rw [← isCompact_univ_iff,← he]
  refine (isCompact_sphere _ _).image_of_continuousOn fun v hv ↦
    (ray_cont ?_).continuousWithinAt
  rintro rfl
  simp at hv
lemma cpunct (V: Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]:
    ConnectedSpace {v: V // v ≠ 0}:=by
  apply (isConnected_iff_connectedSpace (s:=({0}ᶜ: Set V))).mp
  apply isConnected_compl_singleton_of_one_lt_rank
  apply one_lt_rank_of_one_lt_finrank
  rw [← finrank_mul_finrank ℝ ℂ V,Complex.finrank_real_complex]
  have:=finrank_pos (R:=ℂ) (M:=V)
  omega
lemma cp_connected (V: Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]: ConnectedSpace (CPt V):=by
  have:=cpunct V
  let f (x: {v: V // v ≠ 0}):=ray x.val
  have hf: Continuous f:=continuous_iff_continuousAt.mpr fun x ↦
    (ray_cont x.property).comp continuous_subtype_val.continuousAt
  have he: Surjective f:=fun p ↦ ⟨⟨rep p,rep_ne p⟩,ray_rep p⟩
  rw [connectedSpace_iff_univ,← he.range_eq]
  exact isConnected_range hf
lemma PFData.conn_fiber (h: PFData R P W) (x: X):
    IsConnected ((foot (P:=P)) ⁻¹' {x}):=by
  have: Nontrivial (P x).range:=finrank_pos_iff.mp ((h.dim x).symm ▸
    finrank_pos (R:=ℂ) (M:=ℂ × W))
  have:=cpunct (P x).range
  let F:={v: (P x).range // v ≠ 0}
  have hn (v: F): v.val.val ≠ 0:=fun hv ↦ v.property (Subtype.ext hv)
  have he (v: F): P x ∘L (ray v.val.val).val = (ray v.val.val).val:=by
    have hx: P x v.val.val = v.val.val:=by
      obtain ⟨w,hw⟩:=v.val.property
      rw [← hw]; exact h.idem _ _
    rw [ray_val (hn v)]
    ext w
    rw [ContinuousLinearMap.comp_apply,rproj_apply,map_smul,hx]
  let f (v: F): PFib P:=⟨(x,ray v.val.val),he v⟩
  have hf: Continuous f:=by
    have hr: Continuous (fun v: F ↦ ray v.val.val):=
      continuous_iff_continuousAt.mpr fun v ↦
        (ray_cont (hn v)).comp (f:=fun u: F ↦ u.val.val) (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    exact (continuous_const.prodMk hr).subtype_mk _
  suffices range f = (foot (P:=P)) ⁻¹' {x} by rw [← this]; exact isConnected_range hf
  refine Subset.antisymm (range_subset_iff.mpr fun v ↦ rfl) ?_
  rintro ⟨⟨y,p⟩,hp⟩ (hy: y = x)
  subst y
  let z: (P x).range:=⟨rep p,rep p,pfib_eq.mp hp⟩
  have nz: z ≠ 0:=fun h ↦ rep_ne p (congrArg Subtype.val h)
  exact ⟨⟨z,nz⟩,Subtype.ext (Prod.ext rfl (ray_rep p))⟩
lemma PFData.connected [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (h: PFData R P W): ConnectedSpace (PFib P):=by
  have:=cp_compact V
  have:=h.compact
  have hf: Continuous (foot (P:=P)):=continuous_fst.comp continuous_subtype_val
  have hs: Surjective (foot (P:=P)):=fun x ↦ (h.conn_fiber x).nonempty
  have hq:=(hf.isClosedMap.isQuotientMap hf hs).isCoinducing
  rw [connectedSpace_iff_univ]
  exact hq.isConnected_preimage_of_isClosed h.conn_fiber isClosed_univ isConnected_univ
def cpEquiv (V: Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]:
    CPt V ≃ₜ PFib (fun _: E 0 ↦ ContinuousLinearMap.id ℂ V) where
  toFun p:=⟨(0,p),rfl⟩
  invFun:=lineP
  left_inv _:=rfl
  right_inv _:=Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  continuous_toFun:=(continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun:=continuous_snd.comp continuous_subtype_val
def zeroFrame: Stable (AtlasF.flat (E 0)) id (E 0) (fun _ ↦ (univ: Set (E 0))) where
  sm _:=contDiffAt_id
  op _:=0
  ct:=continuous_const
  onto _:=bijOn_univ.mpr
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩
def CPData (V W: Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (h: finrank ℂ V = finrank ℂ (ℂ × W)):
    PFData (AtlasF.flat (E 0)) (fun _ ↦ ContinuousLinearMap.id ℂ V) W where
  sm _:=contDiffAt_const
  ct:=continuous_const
  idem _ _:=rfl
  dim _:=by
    rw [show (ContinuousLinearMap.id ℂ V).range = ⊤ from
      LinearMap.range_eq_top.mpr surjective_id,finrank_top]
    exact h
def CPAtlas (h: finrank ℂ V = finrank ℂ (ℂ × W)):=
  ((CPData V W h).atlas.swapH (cpEquiv V)).model (ContinuousLinearEquiv.uniqueProd ℝ W (E 0))
def cpStable (h: finrank ℂ V = finrank ℂ (ℂ × W)):
    Stable (CPAtlas h) (fun q ↦ ((0:E 0),q.val)) (E 0 × ℂ)
      (fun q ↦ {Z: V →L[ℂ] V | Z ∘L q.val = Z}):=by
  let b:=(((zeroFrame.projective (CPData V W h)).swapH (cpEquiv V)).model
    (ContinuousLinearEquiv.uniqueProd ℝ W (E 0)))
  refine b.post (ContinuousLinearEquiv.uniqueProd ℝ (V →L[ℂ] V) (E 0)) fun q ↦ ?_
  refine ⟨fun z hz ↦ hz.2,fun z _ t _ he ↦ Prod.ext (Subsingleton.elim _ _) he,?_⟩
  exact fun Z hz ↦ ⟨(0,Z),⟨trivial,hz⟩,rfl⟩
abbrev PvC (i: ℕ):=EuclideanSpace ℂ (Fin (i+1))
abbrev PwC (i: ℕ):=Fin i → ℂ
abbrev PMat (i: ℕ):=PvC i →L[ℂ] PvC i
abbrev PLines (l: List ℕ):=∀ i,CPt (PvC (2*l.get i))
abbrev PMats (l: List ℕ):=∀ i,PMat (2*l.get i)
abbrev PCell (l: List ℕ):=∀ i,PwC (2*l.get i)
lemma pv_rank (i: ℕ): finrank ℂ (PvC i) = finrank ℂ (ℂ × PwC i):=by
  simp [finrank_prod,PvC,PwC,add_comm]
lemma cell_rank (l: List ℕ): finrank ℝ (PCell l) = 4 * l.sum:=by
  have he: (∑ i,l.get i) = l.sum:=by rw [← List.sum_ofFn,List.ofFn_get]
  rw [← finrank_mul_finrank ℝ ℂ (PCell l),Complex.finrank_real_complex]
  unfold PCell
  rw [finrank_pi_fintype]
  simp only [PwC,finrank_pi,Fintype.card_fin,← Finset.mul_sum,he]
  ring
lemma lines_compact (l: List ℕ): CompactSpace (PLines l):=by
  have: ∀ i,CompactSpace (CPt (PvC (2*l.get i))):=fun i ↦ cp_compact _
  unfold PLines
  infer_instance
lemma lines_conn (l: List ℕ): ConnectedSpace (PLines l):=by
  have: ∀ i,ConnectedSpace (CPt (PvC (2*l.get i))):=fun i ↦ cp_connected _
  unfold PLines
  infer_instance
def linesAtlas (l: List ℕ): AtlasF (PLines l) (PCell l):=
  AtlasF.all (fun i ↦ CPAtlas (pv_rank (2*l.get i)))
def linesStable (l: List ℕ):
    Stable (linesAtlas l) (fun q i ↦ ((0:E 0),(q i).val))
      (Fin l.length → E 0 × ℂ)
      (fun q ↦ {Z: PMats l | ∀ i,Z i ∘L (q i).val = Z i}):=
  Stable.all (fun i ↦ cpStable (pv_rank (2*l.get i)))
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open Module Metric
variable {k n j m d: ℕ}
def Framed {X H M: Type} [TopologicalSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] (d k: ℕ) (S: X → Set H) (_: Set M):=
  CompactSpace X ∧ ConnectedSpace X ∧
    ∃ R: AtlasF X (E d),(k = 0 ∨ OntoSphere R k) ∧
    ∃ (F: Type) (_: NormedAddCommGroup F) (_: NormedSpace ℝ F) (_: FiniteDimensional ℝ F)
      (U: Type) (_: NormedAddCommGroup U) (_: NormedSpace ℝ U) (_: FiniteDimensional ℝ U)
      (f: X → F),Nonempty (Stable R f U (fun z ↦ (univ: Set M) ×ˢ S z))
variable {M: Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {A: Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {U: Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {B: Set M} {P: M → PMat m}
abbrev pbase (B: Set M) (P: M → PMat m):=fun b: B ↦ P b.val
abbrev World (B: Set M) (P: M → PMat m) (l: List ℕ):=
  PFib (pbase B P) × PLines l
def wSet (B: Set M) (P: M → PMat m) (l: List ℕ) (x: World B P l):
    Set (PMat m × PMats l):=
  {w | P x.1.val.1.val ∘L w.1 ∘L x.1.val.2.val = w.1 ∧ ∀ i,w.2 i ∘L (x.2 i).val = w.2 i}
lemma world_data (R: AtlasF B A)
    (b: Stable R Subtype.val U (fun _ ↦ (univ: Set M)))
    (hs: ContDiff ℝ ∞ P) {r: ℕ} (hr: 0 < r)
    (h: ∀ x ∈ B,P x ∘L P x = P x ∧ finrank ℂ (P x).range = r):
    PFData R (pbase B P) (PwC (r-1)) where
  sm x:=hs.contDiffAt.comp _ (b.sm x)
  ct:=hs.continuous.comp continuous_subtype_val
  idem x v:=DFunLike.congr_fun (h x.val x.property).1 v
  dim x:=by
    rw [show (pbase B P x) = P x.val from rfl,(h _ x.property).2]
    simp [finrank_prod,PwC]
    omega
set_option maxHeartbeats 800000 in
lemma world_frame [CompactSpace B] [ConnectedSpace B] (R: AtlasF B A)
    (b: Stable R Subtype.val U (fun _ ↦ (univ: Set M)))
    (ho: k = 0 ∨ OntoSphere R k) (l: List ℕ) {r: ℕ}
    (h: PFData R (pbase B P) (PwC r)) (hd: finrank ℝ A + 2*r + 4*l.sum = d):
    Framed d k (wSet B P l) (univ: Set M):=by
  have:=cp_compact (PvC m)
  have:=h.compact
  have:=h.connected
  have:=lines_compact l
  have:=lines_conn l
  have he: finrank ℝ (PwC r) = 2*r:=by
    rw [← finrank_mul_finrank ℝ ℂ]
    simp [PwC]
  let L: ((A × PwC r) × PCell l) ≃L[ℝ] E d:=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod,finrank_prod,he,cell_rank,hd]; simp [E])
  let s:=((b.projective h).prod (linesStable l)).model L
  refine ⟨inferInstance,inferInstance,_,ho.imp_right (fun ho ↦
    ((ho.projective h).prod (linesAtlas l)).model L),_,_,_,by infer_instance,_,_,_,by infer_instance,_,
    ⟨s.post (ContinuousLinearEquiv.prodAssoc ℝ M (PMat m) (PMats l)) ?_⟩⟩
  intro x
  let e:=ContinuousLinearEquiv.prodAssoc ℝ M (PMat m) (PMats l)
  refine ⟨fun v hv ↦ ⟨trivial,hv.1.2,hv.2⟩,e.injective.injOn,?_⟩
  exact fun v hv ↦ ⟨e.symm v,⟨⟨trivial,hv.2.1⟩,hv.2.2⟩,e.apply_symm_apply v⟩
abbrev wb (k n: ℕ): Set (Round k × Round (2*(n+2)-k)):=
  if k = 0 then {(0,0)} else
    sphere (0:Round k) 1 ×ˢ sphere (0:Round (2*(n+2)-k)) 1
lemma conn_round (hk: 0 < k): IsConnected (sphere (0:Round k) 1):=
  (isPathConnected_sphere (one_lt_rank_of_one_lt_finrank (by simp [Round,hk]))
    _ zero_le_one).isConnected
set_option maxHeartbeats 800000 in
lemma frame_main (a k n j: ℕ) (l: List ℕ) (ha: j+l.sum=a+1)
    (hk: k=0 ∧ n=0 ∧ j=0 ∨ 0<k ∧ k≤n ∧ n+1<j)
    (m: ℕ) (P: Round k × Round (2*(n+2)-k) → PMat m)
    (hs: ContDiff ℝ ∞ P)
    (h: ∀ b ∈ wb k n,P b ∘L P b = P b ∧
      finrank ℂ (P b).range = if j=0 then 1 else 2*j-(n+1)):
    Framed (4*a+4) k (wSet (wb k n) P l)
      (univ: Set (Round k × Round (2*(n+2)-k))):=by
  rcases hk with ⟨rfl,rfl,rfl⟩ | ⟨h₁,h₂,h₃⟩
  · rw [show wb 0 0 = {(0,0)} by simp [wb]] at h ⊢
    have: ConnectedSpace (↥({(0,0)}: Set (Round 0 × Round (2*(0+2)-0)))):=
      isConnected_iff_connectedSpace.mp isConnected_singleton
    obtain ⟨R,⟨b⟩⟩:=pointFrame ((0,0): Round 0 × Round (2*(0+2)-0))
    apply world_frame R b (Or.inl rfl) l (world_data R b hs (by decide) h)
    simp [E]; omega
  · rw [wb,if_neg h₁.ne'] at h ⊢
    have hi: 0 < 2*(n+2)-k:=by omega
    let A:=sphere (0:Round k) 1 ×ˢ sphere (0:Round (2*(n+2)-k)) 1
    have: CompactSpace A:=isCompact_iff_compactSpace.mp
      ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
    have: ConnectedSpace A:=isConnected_iff_connectedSpace.mp
      ((conn_round h₁).prod (conn_round hi))
    obtain ⟨R,ho,⟨b⟩⟩:=pairFrame h₁ hi
    apply world_frame R b (Or.inr ho) l (world_data R b hs (by split <;> omega) h)
    simp [E,finrank_prod,show j ≠ 0 by omega]
    omega
section
variable {X: Type} [TopologicalSpace X] {R: AtlasF X (E (d+1))}
lemma OntoSphere.part (h: OntoSphere R k):
    letI:=R.chart
    FiberedPart (d:=d) k (fun _ ↦ 0) (univ: Set X):=by
  let:=R.chart
  obtain ⟨f,hf⟩:=h
  have ht (x: X): ContMDiffAt 𝓘(ℝ,E (d+1)) 𝓘(ℝ,Round k) ∞ f x:=
    (R.smooth_iff f x).mp (hf x).1
  refine ⟨f,ContMDiff.contMDiffOn ht,fun x _ _ ↦ ⟨(hf x).2.1,fun v hv ↦ ?_⟩⟩
  obtain ⟨w,hw⟩:=(hf x).2.2 v hv
  refine ⟨w,by rw [mfderiv_const]; rfl,?_⟩
  rw [((ht x).mdifferentiableAt (by simp)).mfderiv]
  simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  exact hw
variable {B F: Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P: AtlasF X B}
def extF (P: AtlasF X B):=(AtlasF.flat ℝ).prod P
def addTime (f: X → F) (z: ℝ × X):=(z.1,f z.2)
lemma addTime_smooth {f: X → F} (h: ∀ x,P.Smooth f x) (z: ℝ × X):
    (extF P).Smooth (addTime f) z:=
  ContDiffAt.prodMap (x:=z.1) (y:=P.e z.2 z.2) (contDiffAt_id (𝕜:=ℝ)) (h z.2)
lemma addTime_der {f: X → F} (h: ∀ x,P.Smooth f x) (x: X) (z: ℝ × B):
    (extF P).der (addTime f) (0,x) z = (z.1,P.der f x z.2):=by
  have he:=AtlasF.der_prod (P:=AtlasF.flat ℝ) (x:=(0:ℝ))
    (f:=id) (show (AtlasF.flat ℝ).Smooth id 0 from contDiffAt_id) (h x)
  change (extF P).der (addTime f) (0,x) =
    ((AtlasF.flat ℝ).der id 0).prodMap (P.der f x) at he
  have hi: (AtlasF.flat ℝ).der id 0 = ContinuousLinearMap.id ℝ ℝ:=fderiv_id
  rw [he,hi]
  rfl
lemma real_chart (R: AtlasF X (E d)) (p: ℝ × X → F):
    letI:=R.chart
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,F) ∞ p →
      (∀ z,(extF R).Smooth p z) ∧
      ∀ z,mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,F) p z = (extF R).der p z:=by
  let:=R.chart
  let: ChartedSpace (ℝ × E d) (ℝ × X):=prodChartedSpace ℝ ℝ (E d) X
  rw [← modelWithCornersSelf_prod]
  intro h
  refine ⟨fun z ↦ ?_,fun z ↦ ?_⟩
  · have hh:=(contMDiffAt_iff.mp (h z)).2
    simp only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hh
    exact hh
  · rw [((h z).mdifferentiableAt (by simp)).mfderiv]
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27191c86d652364c8d273d38d8106421dd49cfc7/proofs/mo-330880.lean#L63-L69 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27191c86d652364c8d273d38d8106421dd49cfc7/statements/mo-330880.lean
section
variable (U V: Type) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
abbrev Hilb (W: Type) [NormedAddCommGroup W] [NormedSpace ℝ W]:=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
def hil (W: Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]:
    W ≃L[ℝ] Hilb W:=ContinuousLinearEquiv.ofFinrankEq (by simp [Hilb])
variable {U V}
def liftHil (A: U →L[ℝ] V): Hilb U →L[ℝ] Hilb V:=
  (hil V).toContinuousLinearMap ∘L A ∘L (hil U).symm.toContinuousLinearMap
def dag (A: U →L[ℝ] V): V →L[ℝ] U:=
  (hil U).symm.toContinuousLinearMap ∘L (ContinuousLinearMap.adjoint (liftHil A)) ∘L
    (hil V).toContinuousLinearMap
lemma dag_smooth: ContDiff ℝ ∞ (dag (U:=U) (V:=V)):=by
  have h: ContDiff ℝ ∞ (liftHil (U:=U) (V:=V)):=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  let a: (Hilb U →L[ℝ] Hilb V) →L[ℝ] Hilb V →L[ℝ] Hilb U:=
    { toFun:=ContinuousLinearMap.adjoint
      map_add':=map_add _
      map_smul':=by intros; simp }
  exact contDiff_const.clm_comp ((a.contDiff.comp h).clm_comp contDiff_const)
def gram (A: U →L[ℝ] V):=dag A ∘L A
lemma gram_inv' {A: U →L[ℝ] V} (ha: Injective A): (gram A).IsInvertible:=by
  let P:=liftHil A
  have hp: Injective P:=(hil V).injective.comp (ha.comp (hil U).symm.injective)
  let B:=(ContinuousLinearMap.adjoint P).comp P
  have h: Injective B.toLinearMap:=P.adjoint_comp_self_injective_iff.mpr hp
  have hi: B.IsInvertible:=⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp h)),rfl⟩
  have e: gram A = (hil U).symm.toContinuousLinearMap ∘L B ∘L
      (hil U).toContinuousLinearMap:=by
    ext x
    simp [gram,dag,B,P,liftHil]
  rw [e,ContinuousLinearMap.isInvertible_equiv_comp,ContinuousLinearMap.isInvertible_comp_equiv]
  exact hi
lemma gram_smooth: ContDiff ℝ ∞ (gram (U:=U) (V:=V)):=dag_smooth.clm_comp contDiff_id
def adjBack (A: U →L[ℝ] V):=(gram A).inverse ∘L dag A
lemma adjBack_smooth {A: U →L[ℝ] V} (ha: Injective A): ContDiffAt ℝ ∞ adjBack A:=
  ((gram_inv' ha).contDiffAt_map_inverse.comp _ gram_smooth.contDiffAt).clm_comp
    dag_smooth.contDiffAt
lemma adjBack_left {A: U →L[ℝ] V} (ha: Injective A):
    adjBack A ∘L A = 1:=by
  rw [adjBack,ContinuousLinearMap.comp_assoc]
  exact (gram_inv' ha).inverse_comp_self
end
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B C': Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C']
  {P: AtlasF Y A} {p: Y → B} {f: Y → C'}
lemma AtlasF.Smooth.der_comp {y i: Y} (h: P.Smooth p y) (hy: y ∈ (P.e i).source):
    P.der p y = fderiv ℝ (p ∘ (P.e i).symm) (P.e i y) ∘L
      fderiv ℝ (P.e i ∘ (P.e y).symm) (P.e y y):=by
  let a:=P.e y
  let b:=P.e i
  have ha: y ∈ a.source:=P.mem y
  have hs: Up (b ∘ a.symm) (a y):=P.shift _ _ _ ha hy
  have hp: DifferentiableAt ℝ (p ∘ b.symm) ((b ∘ a.symm) (a y)):=by
    rw [comp_apply,a.left_inv ha]
    exact (h.inChart hy).differentiableAt (by simp)
  have he: p ∘ a.symm =ᶠ[𝓝 (a y)] (p ∘ b.symm) ∘ (b ∘ a.symm):=by
    filter_upwards [(back_tendsto ha).eventually (b.eventually_left_inverse hy)] with z hz
    simp [hz]
  change fderiv ℝ (p ∘ a.symm) (a y) = fderiv ℝ (p ∘ b.symm) (b y) ∘L _
  rw [he.fderiv_eq,fderiv_comp _ hp hs.diff,comp_apply,a.left_inv ha]
def bOp (p: A →L[ℝ] B) (f: A →L[ℝ] C') (g: B →L[ℝ] B):=
  f ∘L adjBack p ∘L g
lemma bOp_apply {p: A →L[ℝ] B} {f: A →L[ℝ] C'} {g: B →L[ℝ] B}
    (hi: Injective p) {v w} (he: g v = p w): bOp p f g v = f w:=by
  change f (adjBack p (g v)) = f w
  rw [he]
  exact congrArg f (DFunLike.congr_fun (adjBack_left hi) w)
lemma bOp_invar {p: A →L[ℝ] B} {f: A →L[ℝ] C'} {g: B →L[ℝ] B}
    {e: A →L[ℝ] A} (he: Surjective e) (hi: Injective (p ∘L e))
    (hr: range g = range (p ∘L e)): bOp (p ∘L e) (f ∘L e) g = bOp p f g:=by
  have hp: Injective p:=by
    intro u v
    obtain ⟨u,rfl⟩:=he u
    obtain ⟨v,rfl⟩:=he v
    exact fun h ↦ congrArg e (hi h)
  ext v
  obtain ⟨w,hw⟩:=show g v ∈ range (p ∘L e) by rw [← hr]; exact mem_range_self _
  rw [bOp_apply hi hw.symm,bOp_apply hp (w:=e w) hw.symm]
  rfl
lemma bOp_ct {z: X → Y} {g: X → B →L[ℝ] B}
    (hz: Continuous z) (hg: Continuous g)
    (hp: ∀ y,P.Smooth p y) (hf: ∀ y,P.Smooth f y)
    (hi: ∀ x,Injective (P.der p (z x))) (hr: ∀ x,range (g x) = range (P.der p (z x))):
    Continuous (fun x ↦ bOp (P.der p (z x)) (P.der f (z x)) (g x)):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  let a:=P.e (z x)
  have h: z x ∈ a.source:=P.mem (z x)
  have ha: ContinuousAt (fun y ↦ a (z y)) x:=(a.continuousAt h).comp hz.continuousAt
  have cp: ContinuousAt (fun y ↦ fderiv ℝ (p ∘ a.symm) (a (z y))) x:=
    ((ContDiffAt.fderiv_right (hp (z x)) (m:=∞) (by simp)).continuousAt).comp (f:=fun y ↦ a (z y)) ha
  have cf: ContinuousAt (fun y ↦ fderiv ℝ (f ∘ a.symm) (a (z y))) x:=
    ((ContDiffAt.fderiv_right (hf (z x)) (m:=∞) (by simp)).continuousAt).comp (f:=fun y ↦ a (z y)) ha
  have hb:=cf.clm_comp (((adjBack_smooth (hi x)).continuousAt.comp (f:=fun y ↦ fderiv ℝ (p ∘ a.symm) (a (z y))) cp).clm_comp
    (hg.continuousAt (x:=x)))
  apply hb.congr
  filter_upwards [hz.continuousAt (a.open_source.mem_nhds h)] with y hy
  have h₁:=hi y
  have h₂:=hr y
  rw [(hp (z y)).der_comp (i:=z x) hy] at h₁ h₂
  dsimp only [comp_apply]
  rw [(hp (z y)).der_comp (i:=z x) hy,(hf (z y)).der_comp (i:=z x) hy]
  have ht:=P.shift _ _ _ (P.mem (z y)) (show z y ∈ (P.e (z x)).source from hy)
  exact (bOp_invar ((ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ ht.2.ne').surjective) h₁ h₂).symm
lemma bij_after {X Y Z: Type} {s: Set Y} {t: Set Z} {f: X → Y} {g: Y → Z}
    (hr: range f = s) (hb: BijOn (g ∘ f) univ t): BijOn g s t:=by
  subst s
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact hb.mapsTo (mem_univ y)
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    exact congrArg f (hb.injOn (mem_univ a) (mem_univ b) h)
  · intro z hz
    obtain ⟨x,_,hx⟩:=hb.surjOn hz
    exact ⟨f x,mem_range_self x,hx⟩
variable {U H M: Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
def toOut: (ℝ × (M × H)) ≃L[ℝ] H × (ℝ × M):=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ M H).symm.trans
    (ContinuousLinearEquiv.prodComm ℝ (ℝ × M) H)
lemma toOut_bij (S: Set H):
    BijOn (toOut (M:=M)) (univ ×ˢ (univ ×ˢ S)) (S ×ˢ univ):=
  ⟨fun _ h ↦ ⟨h.2.2,trivial⟩,toOut.injective.injOn,
    fun z h ↦ ⟨toOut.symm z,⟨trivial,trivial,h.1⟩,toOut.apply_symm_apply z⟩⟩
lemma Stable.bridge {R: AtlasF X A} {f: X → C'} {S: X → Set H}
    (s: Stable R f U (fun x ↦ (univ: Set M) ×ˢ S x))
    {p: ℝ × X → B} {g: X → B →L[ℝ] B}
    (hg: Continuous g) (hp: ∀ y,(extF R).Smooth p y)
    (hi: ∀ x,Injective ((extF R).der p (0,x)))
    (hr: ∀ x,range (g x) = range ((extF R).der p (0,x)))
    (he: ∀ x,g x ∘L g x = g x):
    ∃ T: C(X,(B × U) →L[ℝ] (H × ℝ × M)),∀ x,BijOn (T x)
      (range (g x) ×ˢ univ) (S x ×ˢ univ):=by
  let l x:=bOp ((extF R).der p (0,x)) ((extF R).der (addTime f) (0,x)) (g x)
  have hl: Continuous l:=bOp_ct (z:=fun x ↦ (0,x))
    (continuous_const.prodMk continuous_id) hg hp (addTime_smooth s.sm) hi hr
  let t x:=((ContinuousLinearMap.id ℝ ℝ).prodMap (s.op x)) ∘L
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ C' U).toContinuousLinearMap ∘L
      (l x).prodMap (ContinuousLinearMap.id ℝ U)
  have ht: Continuous t:=continuous_clm_apply.mpr fun v ↦ (hl.clm_apply (continuous_const (y:=v.1))).fst.prodMk
    (s.ct.clm_apply (((hl.clm_apply (continuous_const (y:=v.1))).snd).prodMk
      (continuous_const (y:=v.2))))
  refine ⟨⟨fun x ↦ toOut.toContinuousLinearMap ∘L t x,
    continuous_const.clm_comp ht⟩,fun x ↦ (toOut_bij (S x)).comp ?_⟩
  let J:=(extF R).der p (0,x)
  apply bij_after (f:=fun z: (ℝ × A) × U ↦ (J z.1,z.2))
  · rw [hr]
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨mem_range_self _,trivial⟩
    · rintro ⟨⟨u,hu⟩,_⟩
      exact ⟨(u,z.2),Prod.ext hu rfl⟩
  have hx:=(bijOn_univ.mpr (bijective_id (α:=ℝ))).prodMap (s.onto x)
  rw [univ_prod_univ] at hx
  apply (hx.comp (bijOn_univ.mpr (ContinuousLinearEquiv.prodAssoc ℝ ℝ A U).bijective)).congr
  intro v _
  have eq: g x (J v.1) = J v.1:=by
    obtain ⟨w,hw⟩:=show J v.1 ∈ range (g x) by rw [hr]; exact mem_range_self _
    rw [← hw]
    exact DFunLike.congr_fun (he x) w
  have hx': l x (J v.1) = (v.1.1,R.der f x v.1.2):=
    (bOp_apply (f:=(extF R).der (addTime f) (0,x)) (hi x) (w:=v.1) eq).trans
      (addTime_der s.sm x _)
  change (v.1.1,s.op x (R.der f x v.1.2,v.2)) =
    ((l x (J v.1)).1,s.op x ((l x (J v.1)).2,v.2))
  rw [hx']
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X]
    {U B H V: Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
def prodTriv (B: Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (e: U ≃L[ℝ] V):=
  (ContinuousLinearEquiv.refl ℝ B).prodCongr e
lemma prodTriv_bij (e: U ≃L[ℝ] V) (s: Set B):
    BijOn (prodTriv B e) (s ×ˢ univ) (s ×ˢ univ):=
  (bijOn_id s).prodMap (bijOn_univ.mpr e.bijective)
lemma bij_rebase {L: X → Set B} {S: X → Set H}
    (T: C(X,(B × U) →L[ℝ] (H × V)))
    (hT: ∀ x,BijOn (T x) (L x ×ˢ univ) (S x ×ˢ univ)):
    ∃ (u v: ℕ) (T': C(X,(B × E u) →L[ℝ] (H × E v))),
      ∀ x,BijOn (T' x) (L x ×ˢ univ) (S x ×ˢ univ):=by
  let i: E (finrank ℝ U) ≃L[ℝ] U:=ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let o: V ≃L[ℝ] E (finrank ℝ V):=ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  refine ⟨_,_,⟨fun x ↦ (prodTriv H o).toContinuousLinearMap ∘L T x ∘L
    (prodTriv B i).toContinuousLinearMap,?_⟩,?_⟩
  · exact continuous_const.clm_comp (T.continuous.clm_comp continuous_const)
  · exact fun x ↦ (prodTriv_bij o _).comp ((hT x).comp (prodTriv_bij i _))
variable {d k: ℕ}
lemma dim_image {J: (ℝ × E d) →L[ℝ] B} {g: B →L[ℝ] B}
    (hi: Injective J) (hr: range g = range J):
    finrank ℝ g.range = d+1:=by
  have he: g.range = J.range:=SetLike.coe_injective hr
  rw [he,LinearMap.finrank_range_of_inj (f:=J.toLinearMap) hi]
  simp [finrank_prod,E,Nat.add_comm]
def RealFrame (d: ℕ) [ChartedSpace (E d) X] (S: X → Set H): Prop:=
  ∃ (p: ℝ × X → D d) (g: C(X,G d)),
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) ∞ p ∧
    (∀ x, let f:=mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) p (0,x)
          Injective f ∧ range (g x).1 = range f) ∧
    (∀ x,finrank ℝ (g x).1.range = d+1) ∧
    (∃ (u v: ℕ) (T: C(X,(D d × E u) →L[ℝ] (H × E v))),∀ x,
      BijOn (T x) (range (g x).1 ×ˢ univ) (S x ×ˢ univ))
variable {M: Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {S: X → Set H}
set_option maxHeartbeats 800000 in
lemma Stable.realize [CompactSpace X] [T2Space X] {R: AtlasF X (E d)} {f: X → B}
    (s: Stable R f U (fun x ↦ (univ: Set M) ×ˢ S x)):
    letI:=R.chart
    RealFrame d S:=by
  let:=R.chart
  have:=R.mfd
  obtain ⟨g,p,hp,hg⟩:=realized_exists (X:=X) (d:=d)
  obtain ⟨h₁,h₂⟩:=real_chart R p hp
  have hi (x: X): Injective ((extF R).der p (0,x)):=by
    rw [← h₂]
    exact (hg x).1
  have hr (x: X): range (g x).val = range ((extF R).der p (0,x)):=by
    rw [← h₂]
    exact (hg x).2
  refine ⟨p,g,hp,hg,fun x ↦ dim_image (hi x) (hr x),?_⟩
  obtain ⟨T,hT⟩:=s.bridge (continuous_subtype_val.comp g.continuous)
    h₁ hi hr (fun x ↦ (g x).property)
  exact bij_rebase T hT
def RealWorld (d k: ℕ) (S: X → Set H): Prop:=
  ∃ (_: T2Space X) (_: CompactSpace X) (_: ConnectedSpace X)
    (_: ChartedSpace (E (d+1)) X) (_: IsManifold 𝓘(ℝ,E (d+1)) ∞ X),
    PositiveAtlas (d+1) X ∧
    (k = 0 ∨ FiberedPart (d:=d) k (fun _ ↦ 0) (univ: Set X)) ∧
    RealFrame (d+1) S
lemma Framed.realize [T2Space X] (h: Framed (d+1) k S (univ: Set M)):
    RealWorld d k S:=by
  obtain ⟨hc,hc',R,ho,F,nF,rF,dF,U,nU,rU,dU,f,⟨s⟩⟩:=h
  exact ⟨inferInstance,hc,hc',R.chart,R.mfd,R.pos,ho.imp_right OntoSphere.part,s.realize⟩
set_option maxHeartbeats 1000000 in
theorem realize_main (a k n j: ℕ) (l: List ℕ) (ha: j+l.sum=a+1)
    (hk: k=0 ∧ n=0 ∧ j=0 ∨ 0<k ∧ k≤n ∧ n+1<j)
    (m: ℕ) (P: Round k × Round (2*(n+2)-k) → PMat m)
    (hs: ContDiff ℝ ∞ P)
    (h: ∀ b ∈ wb k n,P b ∘L P b = P b ∧
      finrank ℂ (P b).range = if j=0 then 1 else 2*j-(n+1)):
    RealWorld (4*a+3) k (wSet (wb k n) P l):=
  (frame_main a k n j l ha hk m P hs h).realize
end MO362233Gauss
end

theorem OMA.solution: OMA.R_mo_362233_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1:=MO362233Gauss.realize_main
