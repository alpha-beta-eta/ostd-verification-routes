import subprocess,sys
r=subprocess.run(["wsl.exe","-e","bash","-lc","bash -l /mnt/d/anneal-ostd-eval/routes/exfat-app/v.sh topdown "+" ".join(sys.argv[1:])],capture_output=True)
sys.stdout.buffer.write(r.stdout+r.stderr)
