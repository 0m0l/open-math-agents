import Mathlib

namespace OMA.S_mo_328301

abbrev Gr {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (F : ℕ → Submodule k V) (n : ℕ) : Type :=
  (F n) ⧸ (F (n - 1)).comap (F n).subtype

def tensorFilt {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (F : ℕ → Submodule k V) (G : ℕ → Submodule k W) (n : ℕ) :
    Submodule k (TensorProduct k V W) :=
  ⨆ (p : ℕ) (q : ℕ) (_ : p + q = n),
    LinearMap.range (TensorProduct.map (F p).subtype (G q).subtype)

theorem main :
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (F : ℕ → Submodule k V) (G : ℕ → Submodule k W),
      F 0 = ⊥ → Monotone F → (⨆ n, F n) = ⊤ →
      G 0 = ⊥ → Monotone G → (⨆ n, G n) = ⊤ →
      ∀ n : ℕ, Nonempty (Gr (tensorFilt F G) n ≃ₗ[k]
        DirectSum (Fin (n + 1)) (fun p => TensorProduct k (Gr F p.1) (Gr G (n - p.1)))) := by
  sorry

end OMA.S_mo_328301
