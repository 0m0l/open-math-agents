import OMAReductions.R_Erdos647_erdos_647_R1_H2_R2
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Assign one later violating predecessor m to each center. A first
coordinate inside its terminal block uniquely identifies the center.
The second coordinate has K n + 4 possibilities, all below τ(m). The
resulting injection bounds the total area by the second divisor moment. -/
namespace Packed647
open ArithmeticFunction.sigma Finset
private abbrev Src := Σ _m : ℕ, ℕ × ℕ
private abbrev Tgt := Σ _w : ℕ × (ℕ × ℕ), ℕ

private def source (X : ℕ) : Finset Src := (Icc 1 X).sigma (fun m => m.divisors ×ˢ m.divisors)
private def triple (X : ℕ) := (Icc 1 X) ×ˢ ((Icc 1 X) ×ˢ (Icc 1 X))
private def target (X : ℕ) : Finset Tgt := (triple X).sigma fun t => Icc 1 (X/(t.1*t.2.1*t.2.2))

private def encode (s : Src) : Tgt :=
  let (a,b) := s.2
  let g := a.gcd b
  ⟨(g,a/g,b/g),s.1/(a.lcm b)⟩
private def decode (z : Tgt) : Src :=
  let (g,u,v) := z.1
  ⟨g*u*v*z.2,(g*u,g*v)⟩

private theorem encode_ok {X : ℕ} {s : Src} (hs : s∈source X) :
    encode s ∈ target X ∧ decode (encode s) = s := by
  obtain ⟨m,a,b⟩ := s
  simp only [source,mem_sigma,mem_Icc,mem_product] at hs
  obtain ⟨⟨hm,hX⟩,ha,hb⟩ := hs
  have pa := Nat.pos_of_mem_divisors ha
  have pb := Nat.pos_of_mem_divisors hb
  let g := a.gcd b
  have pg : 0<g := Nat.gcd_pos_of_pos_left _ pa
  have ga : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gb : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have lc : g*(a/g)*(b/g)=a.lcm b := by
    apply Nat.eq_of_mul_eq_mul_left pg
    calc g*(g*(a/g)*(b/g)) = (g*(a/g))*(g*(b/g)) := by ring
         _ = a*b := by rw [ga,gb]
         _ = g*a.lcm b := (Nat.gcd_mul_lcm a b).symm
  have ld := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
  have pl := Nat.lcm_pos pa pb
  have haX := (Nat.divisor_le ha).trans hX
  have hbX := (Nat.divisor_le hb).trans hX
  have gle := Nat.le_of_dvd pa (Nat.gcd_dvd_left a b)
  have glb := Nat.le_of_dvd pb (Nat.gcd_dvd_right a b)
  constructor
  · change (⟨(g,a/g,b/g),m/(a.lcm b)⟩ : Tgt) ∈ (triple X).sigma _
    simp only [triple,mem_sigma,mem_product,mem_Icc]
    exact ⟨⟨⟨pg,gle.trans haX⟩,⟨Nat.div_pos gle pg,(Nat.div_le_self ..).trans haX⟩,
       ⟨Nat.div_pos glb pg,(Nat.div_le_self ..).trans hbX⟩⟩,
       Nat.div_pos (Nat.le_of_dvd hm ld) pl,by rw [lc]; exact Nat.div_le_div_right hX⟩
  · change (⟨g*(a/g)*(b/g)*(m/(a.lcm b)),g*(a/g),g*(b/g)⟩ : Src) = ⟨m,a,b⟩
    rw [lc,Nat.mul_div_cancel' ld,ga,gb]

theorem moment_count (X : ℕ) : (∑ m ∈ Icc 1 X, (σ 0 m)^2) ≤
    ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ∑ c ∈ Icc 1 X, X/(a*b*c) := by
  have hi : (source X).card ≤ (target X).card := by
    apply card_le_card_of_injOn encode (fun s hs => (encode_ok hs).1)
    intro a ha b hb he
    calc a = decode (encode a) := (encode_ok ha).2.symm
         _ = decode (encode b) := congrArg decode he
         _ = b := (encode_ok hb).2
  simpa [source,target,triple,card_sigma,card_product,Nat.card_Icc,sum_product,
    ArithmeticFunction.sigma_zero_apply,pow_two] using hi

theorem moment_real (X : ℕ) (hx : 0<X) :
    ((∑ m ∈ Icc 1 X, (σ 0 m)^2 : ℕ):ℝ) ≤ (X:ℝ)*(1+Real.log X)^3 := by
  let S := Icc 1 X
  let H : ℝ := ∑ i ∈ S, (i:ℝ)⁻¹
  have hc : H=(harmonic X : ℝ) := by simp [H,S,harmonic_eq_sum_Icc]
  have hb : H ≤ 1+Real.log X := hc ▸ harmonic_le_one_add_log X
  have hH : 0≤H := Finset.sum_nonneg (fun i _ => by positivity)
  calc _ ≤ ((∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, X/(a*b*c) : ℕ):ℝ) := by exact_mod_cast moment_count X
       _ ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (X:ℝ)*(a:ℝ)⁻¹*(b:ℝ)⁻¹*(c:ℝ)⁻¹ := by
         push_cast
         gcongr with a ha b hb' c hc'
         have pa : 0<a := (mem_Icc.mp ha).1
         have pb : 0<b := (mem_Icc.mp hb').1
         have pc : 0<c := (mem_Icc.mp hc').1
         have h := Nat.div_mul_le_self X (a*b*c)
         have h' : ((X/(a*b*c):ℕ):ℝ)*((a:ℝ)*b*c)≤X := by exact_mod_cast h
         have pos : 0 < (a:ℝ)*b*c := by positivity
         have he := (le_div_iff₀ pos).mpr h'
         simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using he
       _ = (X:ℝ)*H^3 := by
         simp only [H,← Finset.mul_sum,← Finset.sum_mul]
         ring
       _ ≤ _ := by gcongr

theorem rectangles (X : ℕ) (S : Finset ℕ) (K D : ℕ → ℕ)
    (limit : ∀ n ∈ S, n ≤ X ∧ D n ≤ K n + 1)
    (gap : ∀ n ∈ S, ∀ t ∈ S, n < t → n + D t ≤ t)
    (bad : ∀ n ∈ S, ∃ m : ℕ, m + K n < n ∧ n + 2 < m + σ 0 m) :
    ∑ n ∈ S, D n * (K n + 4) ≤ ∑ m ∈ Icc 1 X, (σ 0 m)^2 := by
  classical
  let pick (n : ℕ) := if hn : n ∈ S then (bad n hn).choose else 0
  have usePick (n : ℕ) (hn : n ∈ S) :
      pick n + K n < n ∧ n + 2 < pick n + σ 0 (pick n) := by
    simpa only [pick,dif_pos hn] using (bad n hn).choose_spec
  let A : Finset Src := S.sigma fun n => Ioc (n-D n) n ×ˢ range (K n+4)
  let B : Finset Src := (Icc 1 X).sigma fun m => Ioc m (m+σ 0 m) ×ˢ range (σ 0 m)
  let inject (z : Src) : Src := ⟨pick z.1,z.2⟩
  have maps : Set.MapsTo inject (↑A) (↑B) := by
    rintro ⟨n,u,v⟩ mem
    obtain ⟨nm,uv⟩ := mem_sigma.mp mem
    obtain ⟨left,right⟩ := mem_product.mp uv
    obtain ⟨lo,hi⟩ := mem_Ioc.mp left
    have rb := mem_range.mp right
    obtain ⟨cap,width⟩ := limit n nm
    obtain ⟨late,reach⟩ := usePick n nm
    have positive : 0 < pick n := by
      by_contra! z
      rw [show pick n=0 by omega,show σ 0 0=0 by decide] at reach
      omega
    change n-D n < u at lo
    change u ≤ n at hi
    change v < K n+4 at rb
    change (⟨pick n,(u,v)⟩ : Src) ∈ B
    have rangeM : pick n ∈ Icc 1 X := mem_Icc.mpr ⟨positive, by omega⟩
    have rangeU : u ∈ Ioc (pick n) (pick n + σ 0 (pick n)) := mem_Ioc.mpr ⟨by omega, by omega⟩
    have rangeV : v ∈ range (σ 0 (pick n)) := mem_range.mpr (by omega)
    exact mem_sigma.mpr ⟨rangeM, mem_product.mpr ⟨rangeU, rangeV⟩⟩
  have inj : Set.InjOn inject (↑A) := by
    rintro ⟨n,u,v⟩ hn ⟨t,x,y⟩ ht eq
    obtain ⟨nm,uv⟩ := mem_sigma.mp hn
    obtain ⟨tm,xy⟩ := mem_sigma.mp ht
    have left : n-D n < u ∧ u ≤ n := mem_Ioc.mp (mem_product.mp uv).1
    have right : t-D t < x ∧ x ≤ t := mem_Ioc.mp (mem_product.mp xy).1
    have same : (u,v)=(x,y) := congrArg (fun w : Src => w.2) eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have cen : n=t := by
      rcases lt_trichotomy n t with lt|same|gt
      · have := gap n nm t tm lt
        omega
      · exact same
      · have := gap t tm n nm gt
        omega
    subst t
    rfl
  have ar : A.card = ∑ n ∈ S, D n * (K n + 4) := by
    dsimp only [A]
    rw [card_sigma]
    apply sum_congr rfl
    intro n nm
    obtain ⟨_,w⟩ := limit n nm
    have low := (usePick n nm).1
    rw [card_product,Nat.card_Ioc,card_range,Nat.sub_sub_self (by omega : D n ≤ n)]
  have br : B.card = ∑ m ∈ Icc 1 X, (σ 0 m)^2 := by
    simp [B,card_sigma,card_product,Nat.card_Ioc,pow_two]
  rw [←ar,←br]
  exact card_le_card_of_injOn inject maps inj
end Packed647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R2.H1 := by
  intro X S K D xp limit gap bad
  have pack := Packed647.rectangles X S K D limit gap bad
  exact le_trans (by exact_mod_cast pack) (Packed647.moment_real X xp)
