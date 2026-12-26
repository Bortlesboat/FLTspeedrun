import OAI.M147
noncomputable section
open NumberField
variable {«K»} [NFld «K»] {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} {«W» : «L».series.World} {c}
local notation "μ" => Gal(«K»/ℚ)
variable {q}
def foo (n : ℕ) := n + 1
