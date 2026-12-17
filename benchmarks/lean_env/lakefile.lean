import Lake
open Lake DSL

package "MuPVLean" where
  version := v!"0.1.0"

@[default_target]
lean_lib «MuPVLean» where
  -- add library configuration options here
