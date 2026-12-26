import OAI.M147
noncomputable section
open NumberField
variable {«K»} [NFld «K»] {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} {«W» : «L».series.World} {c}
local notation "μ" => Gal(«K»/ℚ)
variable {χ : NeutralSubstitution.Row «K»}
def _root_.AlgEquiv.tapped_conj (σ : μ) {y : W.Val k 𝓞 «K»} {t}
    (hy : W.HasTapMod c t 0 y) := hy.map k ⟨mk (σ • ·) smul_zero _, smul_add _⟩
