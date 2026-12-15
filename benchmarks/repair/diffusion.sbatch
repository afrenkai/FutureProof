#!/bin/bash
#SBATCH --job-name=fp-diffusion
#SBATCH --partition=short
#SBATCH --gres=gpu:rtx_pro_6000_b:1
#SBATCH --cpus-per-task=6
#SBATCH --mem=96G
#SBATCH --time=00:30:00
#SBATCH --output=diffusion-%j.log
set -euo pipefail
export PATH="$HOME/.local/bin:$PATH" UV_CACHE_DIR="/scratch/$USER/uv-cache"
export HF_HOME="/scratch/$USER/huggingface" HF_HUB_OFFLINE=1
export TOKENIZERS_PARALLELISM=false OMP_NUM_THREADS="$SLURM_CPUS_PER_TASK"
if [[ -n ${SLURM_JOB_GPUS:-} ]]; then
  nvidia-smi --query-gpu=name,memory.total,memory.free --format=csv
fi
dataset=${1:-requests.jsonl}
uv run --no-project --python .venv/bin/python diffusion.py \
  --requests "$dataset" --output "answers-$SLURM_JOB_ID.jsonl" "${@:2}"
