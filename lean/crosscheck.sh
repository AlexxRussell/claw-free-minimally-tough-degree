#!/usr/bin/env bash
# Optional second kernel. Run after build.sh. Exports the main theorems with leanexport and
# checks the export with nanoda, permitting only the three standard axioms.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
TOOLCHAIN="leanprover--lean4---v4.37.1"
if [ -z "${LEAN_BIN:-}" ]; then
  for h in "${ELAN_HOME:-}" "$HOME/.local/share/left-to-solve/elan"; do
    if [ -n "$h" ] && [ -x "$h/toolchains/$TOOLCHAIN/bin/lean" ]; then LEAN_BIN="$h/toolchains/$TOOLCHAIN/bin"; break; fi
  done
fi
export PATH="${LEAN_BIN:+$LEAN_BIN:}$PATH"
export LEAN_PATH="$PWD/.build"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
leanexport AuditClawFree -- ClawFree.clawfree_min_tough_degree_bounds \
  ClawFree.clawfree_min_tough_two_exact ClawFree.clawfree_min_tough_eight_le_22 \
  ClawFree.sharpness_half_integers AuditClawFree.audit_main_bounds_unfolded \
  AuditClawFree.audit_t2_exact_4 AuditClawFree.audit_t8_le_22 \
  AuditClawFree.audit_sharpness_unfolded AuditClawFree.audit_G4_params \
  AuditClawFree.audit_G5_params AuditClawFree.audit_G16_params > "$TMP/export"
cat > "$TMP/config.json" <<JSON
{ "export_file_path": "$TMP/export", "use_stdin": false, "num_threads": 4,
  "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "pp_declars": ["ClawFree.clawfree_min_tough_degree_bounds", "ClawFree.sharpness_half_integers"],
  "pp_to_stdout": true, "print_success_message": true }
JSON
nanoda_bin "$TMP/config.json"
